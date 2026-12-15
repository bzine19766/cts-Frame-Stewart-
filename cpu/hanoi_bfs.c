/*
 * hanoi_bfs.c -- CPU (OpenMP) reference for the Frame-Stewart verifier.
 *
 * Theorem used (generalises the lower-bound proof of lecture §14 to p pegs):
 *     H_p(n) = 2 d + 1,
 *     d = min distance, in the (n-1)-disk physical CTS with all disks starting on
 *         peg 0, to the set G = { no disk on peg 0, at least one other peg empty }.
 * So one breadth-first search over p^(n-1) configurations, stopped at the first
 * level meeting G, gives the exact optimum H_p(n), which is compared with F_p(n).
 *
 * Representation: configuration = base-p number, digit i = peg of disk i
 * (disk 0 smallest).  One 2-bit mark per configuration, 16 per 32-bit word:
 *     0 unvisited, 1/2 frontier (alternating by level parity), 3 closed.
 * At level L: cur = 1 + (L&1), nxt = 2 - (L&1).  Expanding a word ORs nxt into
 * unvisited neighbour slots and then ORs (3^cur) into its cur slots (cur -> 3).
 * Slot values only change 0 -> nxt or cur -> 3 during a level, so the scheme is
 * race-free with atomic OR and never re-expands a configuration.
 *
 * Build: gcc -O3 -march=native -fopenmp hanoi_bfs.c -o hanoi_bfs_cpu
 * Usage: ./hanoi_bfs_cpu p n [--quiet]
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <omp.h>

#define MAXD 32
#define MAXP 8

static int P, M;                 /* pegs, small disks (= n-1) */
static uint64_t NSTATES, PW[MAXD + 1];

static uint64_t fs(int p, int n) /* Frame-Stewart number F_p(n) */
{
    static uint64_t memo[MAXP + 1][64];
    static int init = 0;
    if (!init) { memset(memo, 0xff, sizeof memo); init = 1; }
    if (n == 0) return 0;
    if (p == 3) return (n >= 63) ? UINT64_MAX : ((1ULL << n) - 1);
    if (n == 1) return 1;
    if (memo[p][n] != UINT64_MAX) return memo[p][n];
    uint64_t best = UINT64_MAX;
    for (int k = 1; k < n; k++) {
        uint64_t a = fs(p, k), b = fs(p - 1, n - k);
        if (a == UINT64_MAX || b == UINT64_MAX) continue;
        if (2 * a + b < best) best = 2 * a + b;
    }
    return memo[p][n] = best;
}

static inline int decode(uint64_t idx, int *dig)
{
    for (int i = 0; i < M; i++) { dig[i] = (int)(idx % P); idx /= P; }
    return 0;
}

static inline int in_G(const int *dig)
{
    unsigned used = 0;
    for (int i = 0; i < M; i++) { if (dig[i] == 0) return 0; used |= 1u << dig[i]; }
    return __builtin_popcount(used) <= P - 2;
}

/* match mask: bit 2j set iff slot j of w equals v (v in 0..3) */
static inline uint32_t match(uint32_t w, uint32_t v)
{
    uint32_t pat = v * 0x55555555u;
    uint32_t x = w ^ pat;
    return ~(x | (x >> 1)) & 0x55555555u;
}

int main(int argc, char **argv)
{
    if (argc < 3) { fprintf(stderr, "usage: %s p n [--quiet]\n", argv[0]); return 1; }
    P = atoi(argv[1]); int n = atoi(argv[2]); M = n - 1;
    int quiet = (argc > 3 && !strcmp(argv[3], "--quiet"));
    if (P < 3 || P > MAXP || n < 1 || M > MAXD) { fprintf(stderr, "bad p/n\n"); return 1; }

    uint64_t F = fs(P, n);
    if (M == 0) { printf("p=%d n=%d d=0 H=1 F=%llu %s\n", P, n,
                         (unsigned long long)F, F == 1 ? "MATCH" : "MISMATCH"); return 0; }

    PW[0] = 1; for (int i = 1; i <= M; i++) PW[i] = PW[i - 1] * P;
    NSTATES = PW[M];
    uint64_t NW = (NSTATES + 15) / 16;
    uint32_t *A = (uint32_t *)calloc(NW, sizeof(uint32_t));
    if (!A) { fprintf(stderr, "alloc %llu bytes failed\n", (unsigned long long)(NW * 4)); return 1; }

    double t0 = omp_get_wtime();
    A[0] = 1;                                    /* start state 0, level 0, mark 1 */
    uint64_t visited = 1, frontier = 1, hits = 0;
    int d = -1;

    for (int L = 0; frontier > 0; L++) {
        uint32_t cur = 1 + (L & 1), nxt = 2 - (L & 1), close = 3u ^ cur;
        uint64_t newc = 0, hitc = 0;
        #pragma omp parallel for schedule(dynamic, 4096) reduction(+:newc,hitc)
        for (uint64_t w = 0; w < NW; w++) {
            uint32_t mm = match(__atomic_load_n(&A[w], __ATOMIC_RELAXED), cur);
            if (!mm) continue;
            uint32_t closemask = 0;
            while (mm) {
                int b = __builtin_ctz(mm); mm &= mm - 1;
                int j = b >> 1;
                uint64_t idx = w * 16 + j;
                closemask |= close << (2 * j);
                int dig[MAXD], top[MAXP];
                decode(idx, dig);
                for (int q = 0; q < P; q++) top[q] = -1;
                for (int i = M - 1; i >= 0; i--) top[dig[i]] = i;
                for (int a = 0; a < P; a++) {
                    int t = top[a]; if (t < 0) continue;
                    for (int bq = 0; bq < P; bq++) {
                        if (bq == a || (top[bq] >= 0 && top[bq] < t)) continue;
                        uint64_t ni = idx + (uint64_t)bq * PW[t] - (uint64_t)a * PW[t];
                        uint64_t nw = ni >> 4; int sh = 2 * (int)(ni & 15);
                        uint32_t cv = __atomic_load_n(&A[nw], __ATOMIC_RELAXED);
                        if ((cv >> sh) & 3u) continue;
                        uint32_t old = __atomic_fetch_or(&A[nw], nxt << sh, __ATOMIC_RELAXED);
                        if (((old >> sh) & 3u) == 0) {
                            newc++;
                            int nd[MAXD]; memcpy(nd, dig, sizeof(int) * M); nd[t] = bq;
                            if (in_G(nd)) hitc++;
                        }
                    }
                }
            }
            __atomic_fetch_or(&A[w], closemask, __ATOMIC_RELAXED);
        }
        visited += newc; frontier = newc;
        if (!quiet) fprintf(stderr, "level %3d -> %3d : new %llu  G-hits %llu\n",
                            L, L + 1, (unsigned long long)newc, (unsigned long long)hitc);
        if (hitc) { d = L + 1; hits = hitc; break; }
    }
    double t1 = omp_get_wtime();
    uint64_t H = 2ULL * (uint64_t)d + 1;
    printf("p=%d n=%d states=%llu d=%d H=2d+1=%llu F=%llu %s  |G at depth d|=%llu "
           "visited=%llu time=%.3fs threads=%d\n",
           P, n, (unsigned long long)NSTATES, d, (unsigned long long)H,
           (unsigned long long)F, (d >= 0 && H == F) ? "MATCH" : "MISMATCH",
           (unsigned long long)hits, (unsigned long long)visited, t1 - t0,
           omp_get_max_threads());
    free(A);
    return (d >= 0 && H == F) ? 0 : 2;
}
