/*
 * hanoi_bfs.cu -- GPU verifier for the Frame-Stewart conjecture (p pegs, n disks).
 *
 * Same algorithm, encoding and output line as the CPU reference hanoi_bfs.c:
 *
 *   H_p(n) = 2 d + 1,  d = BFS distance in the (n-1)-disk physical CTS from
 *   "all on peg 0" to G = { no disk on peg 0, some other peg empty }.
 *
 * Configuration = base-p number (digit i = peg of disk i, disk 0 smallest);
 * one 2-bit mark per configuration, 16 per 32-bit word:
 *   0 unvisited, 1/2 frontier (alternating with level parity), 3 closed.
 * In CTS terms each BFS level is a frontier of the layered (well-founded) CTS of
 * lecture Part V restricted to the half problem; one kernel launch evaluates one
 * frontier in parallel, and the tropical valuation is the level index.
 *
 * Build : nvcc -O3 -arch=sm_80 hanoi_bfs.cu -o hanoi_bfs_gpu      (sm_90 for H100)
 * Usage : ./hanoi_bfs_gpu p n [--quiet] [--managed] [--csv file]
 *         --managed  use cudaMallocManaged (array larger than GPU memory, slower)
 *         --csv      write per-level frontier sizes "level,new,G_hits"
 * Exit  : 0 if H == F_p(n), 2 if mismatch, 1 on error.
 */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <cuda_runtime.h>

#define MAXD 32
#define MAXP 8
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
    fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); \
    exit(1); } } while (0)

__constant__ unsigned long long cPW[MAXD + 1];

static uint64_t fs(int p, int n)            /* Frame-Stewart number F_p(n) */
{
    static uint64_t memo[MAXP + 1][64];
    static bool init = false;
    if (!init) { memset(memo, 0xff, sizeof memo); init = true; }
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

__device__ __forceinline__ uint32_t match2(uint32_t w, uint32_t v)
{
    uint32_t x = w ^ (v * 0x55555555u);
    return ~(x | (x >> 1)) & 0x55555555u;
}

template <int P>
__global__ void expand_level(uint32_t *A, unsigned long long NW, int M,
                             uint32_t cur, uint32_t nxt, uint32_t close,
                             unsigned long long *counters)
{
    unsigned long long newc = 0, hitc = 0;
    const unsigned long long stride = (unsigned long long)gridDim.x * blockDim.x;
    for (unsigned long long w = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x;
         w < NW; w += stride) {
        uint32_t mm = match2(*((volatile uint32_t *)&A[w]), cur);
        if (!mm) continue;
        uint32_t closemask = 0;
        while (mm) {
            int b = __ffs(mm) - 1; mm &= mm - 1;
            int j = b >> 1;
            unsigned long long idx = w * 16ULL + (unsigned long long)j;
            closemask |= close << (2 * j);

            int dig[MAXD], top[P];
            unsigned long long t_ = idx;
            #pragma unroll 4
            for (int i = 0; i < M; i++) { dig[i] = (int)(t_ % P); t_ /= P; }
            #pragma unroll
            for (int q = 0; q < P; q++) top[q] = -1;
            for (int i = M - 1; i >= 0; i--) top[dig[i]] = i;
            /* "used pegs" mask and presence of peg 0, for the incremental G test */
            uint32_t cnt[P];
            #pragma unroll
            for (int q = 0; q < P; q++) cnt[q] = 0;
            for (int i = 0; i < M; i++) cnt[dig[i]]++;

            #pragma unroll
            for (int a = 0; a < P; a++) {
                int t = top[a]; if (t < 0) continue;
                #pragma unroll
                for (int bq = 0; bq < P; bq++) {
                    if (bq == a || (top[bq] >= 0 && top[bq] < t)) continue;
                    unsigned long long ni = idx + (unsigned long long)bq * cPW[t]
                                                - (unsigned long long)a * cPW[t];
                    unsigned long long nw = ni >> 4; int sh = 2 * (int)(ni & 15ULL);
                    uint32_t cv = *((volatile uint32_t *)&A[nw]);
                    if ((cv >> sh) & 3u) continue;
                    uint32_t old = atomicOr(&A[nw], nxt << sh);
                    if (((old >> sh) & 3u) == 0) {
                        newc++;
                        /* successor: disk t moves a -> bq */
                        int used = 0, zero = 0;
                        #pragma unroll
                        for (int q = 0; q < P; q++) {
                            uint32_t c = cnt[q] - (q == a) + (q == bq);
                            if (c) { used++; if (q == 0) zero = 1; }
                        }
                        if (!zero && used <= P - 2) hitc++;
                    }
                }
            }
        }
        atomicOr(&A[w], closemask);
    }
    /* block reduction of the two counters */
    __shared__ unsigned long long sN, sH;
    if (threadIdx.x == 0) { sN = 0; sH = 0; }
    __syncthreads();
    if (newc) atomicAdd(&sN, newc);
    if (hitc) atomicAdd(&sH, hitc);
    __syncthreads();
    if (threadIdx.x == 0) {
        if (sN) atomicAdd(&counters[0], sN);
        if (sH) atomicAdd(&counters[1], sH);
    }
}

template <int P>
static void launch(int grid, int block, uint32_t *A, unsigned long long NW, int M,
                   uint32_t cur, uint32_t nxt, uint32_t close, unsigned long long *ctr)
{
    expand_level<P><<<grid, block>>>(A, NW, M, cur, nxt, close, ctr);
}

int main(int argc, char **argv)
{
    if (argc < 3) { fprintf(stderr, "usage: %s p n [--quiet] [--managed] [--csv f]\n", argv[0]); return 1; }
    int P = atoi(argv[1]), n = atoi(argv[2]), M = n - 1;
    bool quiet = false, managed = false; const char *csv = nullptr;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--quiet")) quiet = true;
        else if (!strcmp(argv[i], "--managed")) managed = true;
        else if (!strcmp(argv[i], "--csv") && i + 1 < argc) csv = argv[++i];
    }
    if (P < 3 || P > 6 || n < 1 || M > MAXD) { fprintf(stderr, "supported: 3<=p<=6, 1<=n<=%d\n", MAXD + 1); return 1; }

    uint64_t F = fs(P, n);
    if (M == 0) { printf("p=%d n=%d d=0 H=1 F=%llu %s\n", P, n, (unsigned long long)F,
                         F == 1 ? "MATCH" : "MISMATCH"); return F == 1 ? 0 : 2; }

    unsigned long long PW[MAXD + 1]; PW[0] = 1;
    for (int i = 1; i <= M; i++) PW[i] = PW[i - 1] * P;
    unsigned long long NS = PW[M], NW = (NS + 15) / 16;
    size_t bytes = NW * sizeof(uint32_t);
    CK(cudaMemcpyToSymbol(cPW, PW, sizeof PW));

    size_t freeB, totB; CK(cudaMemGetInfo(&freeB, &totB));
    if (!managed && bytes > freeB) {
        fprintf(stderr, "need %.2f GB, GPU has %.2f GB free; rerun with --managed\n",
                bytes / 1e9, freeB / 1e9);
        return 1;
    }
    uint32_t *A; unsigned long long *ctr;
    if (managed) CK(cudaMallocManaged(&A, bytes)); else CK(cudaMalloc(&A, bytes));
    CK(cudaMalloc(&ctr, 2 * sizeof(unsigned long long)));
    CK(cudaMemset(A, 0, bytes));
    uint32_t one = 1; CK(cudaMemcpy(A, &one, sizeof one, cudaMemcpyHostToDevice));

    int dev; cudaDeviceProp prop; CK(cudaGetDevice(&dev)); CK(cudaGetDeviceProperties(&prop, dev));
    int block = 256, grid = prop.multiProcessorCount * 32;
    FILE *fc = csv ? fopen(csv, "w") : nullptr;
    if (fc) fprintf(fc, "level,new,G_hits\n");

    auto t0 = std::chrono::steady_clock::now();
    unsigned long long visited = 1, frontier = 1, hits = 0; int d = -1;
    for (int L = 0; frontier > 0; L++) {
        uint32_t cur = 1 + (L & 1), nxt = 2 - (L & 1), close = 3u ^ cur;
        CK(cudaMemset(ctr, 0, 2 * sizeof(unsigned long long)));
        switch (P) {
            case 3: launch<3>(grid, block, A, NW, M, cur, nxt, close, ctr); break;
            case 4: launch<4>(grid, block, A, NW, M, cur, nxt, close, ctr); break;
            case 5: launch<5>(grid, block, A, NW, M, cur, nxt, close, ctr); break;
            case 6: launch<6>(grid, block, A, NW, M, cur, nxt, close, ctr); break;
        }
        CK(cudaGetLastError());
        unsigned long long h[2];
        CK(cudaMemcpy(h, ctr, sizeof h, cudaMemcpyDeviceToHost));   /* also syncs */
        visited += h[0]; frontier = h[0];
        if (fc) fprintf(fc, "%d,%llu,%llu\n", L + 1, h[0], h[1]);
        if (!quiet) fprintf(stderr, "level %3d -> %3d : new %llu  G-hits %llu\n", L, L + 1, h[0], h[1]);
        if (h[1]) { d = L + 1; hits = h[1]; break; }
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    unsigned long long H = 2ULL * (unsigned long long)d + 1;
    bool ok = (d >= 0 && H == F);
    printf("p=%d n=%d states=%llu d=%d H=2d+1=%llu F=%llu %s  |G at depth d|=%llu "
           "visited=%llu time=%.3fs gpu=%s\n", P, n, NS, d, H, (unsigned long long)F,
           ok ? "MATCH" : "MISMATCH", hits, visited, secs, prop.name);
    if (fc) fclose(fc);
    cudaFree(A); cudaFree(ctr);
    return ok ? 0 : 2;
}
