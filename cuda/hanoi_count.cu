/*
 * hanoi_count.cu -- exact optimum AND number of optimal solutions, p pegs, n disks.
 *
 * Theory (CTS paper, optimum-with-count monoid, Def. 2.4):
 *   H_p(n) = 2d + 1, d = distance in the (n-1)-disk physical CTS from
 *            "all on peg 0" to G = {no disk on peg 0, some other peg empty};
 *   N_p(n) = sum over midpoints s at depth d with pegs 0 and goal empty of c(s)^2,
 *            c(s) = number of shortest paths from the start to s.
 * (In an optimal solution the largest disk moves exactly once, from peg 0 to the
 *  goal; the prefix is a shortest path to s, the suffix is the reverse of one with
 *  pegs 0 and goal swapped, which fixes s.)  N_4 reproduces OEIS A143807.
 *
 * Algorithm: layered BFS that stores only the frontiers (Korf's frontier search for
 * undirected graphs): a neighbour of level L lies in level L-1, L or L+1, so
 *   next = reduce_by_key(sort(successors of cur)) \ cur \ prev,
 * with path counts summed by reduce_by_key (the counting valuation).  The current
 * frontier is expanded in chunks to bound memory.
 *
 * The file is pure Thrust, so the SAME source builds for the GPU and, for testing,
 * for the CPU with the OpenMP backend:
 *   GPU : nvcc -O3 -arch=sm_75 -x cu hanoi_count.cu -o hanoi_count_gpu
 *   CPU : g++ -O3 -fopenmp -x c++ -DTHRUST_DEVICE_SYSTEM=THRUST_DEVICE_SYSTEM_OMP \
 *             -I<cccl include> hanoi_count.cu -o hanoi_count_cpu
 * Usage: ./hanoi_count p n [--chunk K] [--csv file] [--quiet]
 */
#include <thrust/device_vector.h>
#include <thrust/host_vector.h>
#include <thrust/sort.h>
#include <thrust/reduce.h>
#include <thrust/scan.h>
#include <thrust/transform.h>
#include <thrust/for_each.h>
#include <thrust/count.h>
#include <thrust/copy.h>
#include <thrust/merge.h>
#include <thrust/set_operations.h>
#include <thrust/functional.h>
#include <thrust/iterator/counting_iterator.h>
#include <thrust/iterator/constant_iterator.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <algorithm>

#ifdef __CUDACC__
#define HD __host__ __device__
#else
#define HD
#endif

typedef unsigned long long u64;
typedef thrust::device_vector<u64> dvec;
#define MAXD 32
#define MAXP 8

struct Ctx { int P, M, goal; u64 pw[MAXD + 1]; };

/* successors of configuration idx; writes them to out (if non-null), returns count */
HD inline int successors(const Ctx &c, u64 idx, u64 *out)
{
    int dig[MAXD], top[MAXP];
    for (int q = 0; q < c.P; q++) top[q] = -1;
    u64 t = idx;
    for (int i = 0; i < c.M; i++) { dig[i] = (int)(t % c.P); t /= c.P; }
    for (int i = c.M - 1; i >= 0; i--) top[dig[i]] = i;
    int k = 0;
    for (int a = 0; a < c.P; a++) {
        int s = top[a]; if (s < 0) continue;
        for (int b = 0; b < c.P; b++) {
            if (b == a || (top[b] >= 0 && top[b] < s)) continue;
            if (out) out[k] = idx - (u64)a * c.pw[s] + (u64)b * c.pw[s];
            k++;
        }
    }
    return k;
}

struct CountSucc {
    Ctx c; HD u64 operator()(u64 idx) const { return (u64)successors(c, idx, nullptr); }
};
struct WriteSucc {
    Ctx c; const u64 *ck, *cv, *off; u64 base; u64 *ok, *ov;
    HD void operator()(u64 i) const {
        u64 o = off[i - base];
        int k = successors(c, ck[i], ok + o);
        for (int j = 0; j < k; j++) ov[o + j] = cv[i];
    }
};
/* G: no disk on peg 0 and at least one of pegs 1..P-1 empty */
struct InG {
    Ctx c; HD bool operator()(u64 idx) const {
        unsigned used = 0;
        for (int i = 0; i < c.M; i++) { int g = (int)(idx % c.P); idx /= c.P;
            if (g == 0) return false; used |= 1u << g; }
        int n = 0; for (int q = 0; q < c.P; q++) n += (used >> q) & 1u;
        return n <= c.P - 2;
    }
};
/* midpoint: pegs 0 and goal empty */
struct IsMid {
    Ctx c; HD bool operator()(u64 idx) const {
        for (int i = 0; i < c.M; i++) { int g = (int)(idx % c.P); idx /= c.P;
            if (g == 0 || g == c.goal) return false; }
        return true;
    }
};

static u64 fs(int p, int n)
{
    static u64 memo[MAXP + 1][64]; static bool init = false;
    if (!init) { memset(memo, 0xff, sizeof memo); init = true; }
    if (n == 0) return 0;
    if (p == 3) return (1ULL << n) - 1;
    if (n == 1) return 1;
    if (memo[p][n] != ~0ULL) return memo[p][n];
    u64 best = ~0ULL;
    for (int k = 1; k < n; k++) { u64 v = 2 * fs(p, k) + fs(p - 1, n - k); if (v < best) best = v; }
    return memo[p][n] = best;
}

static std::string u128s(unsigned __int128 x)
{
    if (x == 0) return "0";
    std::string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end()); return s;
}

/* keys/values a (sorted, reduced) MINUS keys b (sorted) -> out */
static void subtract(dvec &ak, dvec &av, const dvec &bk, dvec &ok, dvec &ov)
{
    ok.resize(ak.size()); ov.resize(ak.size());
    if (bk.empty()) { ok = ak; ov = av; return; }
    auto e = thrust::set_difference_by_key(ak.begin(), ak.end(), bk.begin(), bk.end(),
                                           av.begin(), thrust::make_constant_iterator<u64>(0),
                                           ok.begin(), ov.begin());
    ok.resize(e.first - ok.begin()); ov.resize(e.second - ov.begin());
}

int main(int argc, char **argv)
{
    if (argc < 3) { fprintf(stderr, "usage: %s p n [--chunk K] [--csv f] [--quiet]\n", argv[0]); return 1; }
    Ctx c; c.P = atoi(argv[1]); int n = atoi(argv[2]); c.M = n - 1; c.goal = c.P - 1;
    u64 chunk = 1ULL << 22; const char *csv = nullptr; bool quiet = false;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--chunk") && i + 1 < argc) chunk = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--csv") && i + 1 < argc) csv = argv[++i];
        else if (!strcmp(argv[i], "--quiet")) quiet = true;
    }
    if (c.P < 3 || c.P > MAXP || n < 1 || c.M > MAXD) { fprintf(stderr, "bad p/n\n"); return 1; }
    u64 F = fs(c.P, n);
    if (c.M == 0) { printf("p=%d n=%d d=0 H=1 F=%llu %s N=1 midpoints=1\n", c.P, n, F, F == 1 ? "MATCH" : "MISMATCH"); return 0; }
    c.pw[0] = 1; for (int i = 1; i <= c.M; i++) c.pw[i] = c.pw[i - 1] * c.P;

    FILE *fc = csv ? fopen(csv, "w") : nullptr;
    if (fc) fprintf(fc, "level,new,G_hits,maxpaths\n");
    auto t0 = std::chrono::steady_clock::now();

    dvec prev, cur(1, 0ULL), curv(1, 1ULL);         /* start: index 0, one path */
    dvec cnt, off, ck, cv, rk, rv, tk, tv, uk, uv, nk, nv, mk, mv;
    u64 visited = 1, maxc = 1; int d = -1; bool overflow = false;
    /* Overflow certificate (added 14 Dec 2026).  A count at level k+1 is a sum of at most
       b = C(p,2) counts of level k (one per legal move into the configuration), and every
       partial sum formed by the chunked reductions is bounded by that full sum.  So if
       b * max_k <= 2^64-1, no 64-bit reduction producing level k+1 can wrap.  safe64 records
       that this held before every level actually computed. */
    const u64 bmoves = (u64)c.P * (u64)(c.P - 1) / 2;
    bool safe64 = true; u64 mxprev = 1;            /* level 0: one path */
    double headroom = 64.0;                        /* min over levels of 64 - log2(b*max_k) */
    unsigned __int128 N = 0; u64 mids = 0, hits = 0; bool sum128ok = true;

    for (int L = 0; !cur.empty(); L++) {
        nk.clear(); nv.clear();
        if (mxprev > UINT64_MAX / bmoves) safe64 = false;   /* next level not certified */
        { double hb = 64.0 - std::log2((double)bmoves * (double)mxprev); if (hb < headroom) headroom = hb; }
        for (u64 s = 0; s < cur.size(); s += chunk) {
            u64 e = std::min<u64>(cur.size(), s + chunk), m = e - s;
            cnt.resize(m); off.resize(m);
            thrust::transform(cur.begin() + s, cur.begin() + e, cnt.begin(), CountSucc{c});
            thrust::exclusive_scan(cnt.begin(), cnt.end(), off.begin());
            u64 tot = (u64)off[m - 1] + (u64)cnt[m - 1];
            ck.resize(tot); cv.resize(tot);
            WriteSucc w{c, thrust::raw_pointer_cast(cur.data()), thrust::raw_pointer_cast(curv.data()),
                        thrust::raw_pointer_cast(off.data()), s,
                        thrust::raw_pointer_cast(ck.data()), thrust::raw_pointer_cast(cv.data())};
            thrust::for_each(thrust::counting_iterator<u64>(s), thrust::counting_iterator<u64>(e), w);
            thrust::sort_by_key(ck.begin(), ck.end(), cv.begin());
            rk.resize(tot); rv.resize(tot);
            auto r = thrust::reduce_by_key(ck.begin(), ck.end(), cv.begin(), rk.begin(), rv.begin());
            rk.resize(r.first - rk.begin()); rv.resize(r.second - rv.begin());
            subtract(rk, rv, cur, tk, tv);
            subtract(tk, tv, prev, uk, uv);
            if (nk.empty()) { nk.swap(uk); nv.swap(uv); continue; }
            mk.resize(nk.size() + uk.size()); mv.resize(mk.size());
            thrust::merge_by_key(nk.begin(), nk.end(), uk.begin(), uk.end(),
                                 nv.begin(), uv.begin(), mk.begin(), mv.begin());
            nk.resize(mk.size()); nv.resize(mk.size());
            auto r2 = thrust::reduce_by_key(mk.begin(), mk.end(), mv.begin(), nk.begin(), nv.begin());
            nk.resize(r2.first - nk.begin()); nv.resize(r2.second - nv.begin());
        }
        cnt.clear(); cnt.shrink_to_fit(); off.clear(); off.shrink_to_fit();
        ck.clear(); ck.shrink_to_fit(); cv.clear(); cv.shrink_to_fit();
        prev.swap(cur); cur.swap(nk); curv.swap(nv);
        if (cur.empty()) break;
        visited += cur.size();
        u64 mx = thrust::reduce(curv.begin(), curv.end(), 0ULL, thrust::maximum<u64>());
        if (mx > maxc) maxc = mx;
        mxprev = mx;
        if (mx > (1ULL << 62)) overflow = true;
        u64 h = thrust::count_if(cur.begin(), cur.end(), InG{c});
        if (fc) fprintf(fc, "%d,%llu,%llu,%llu\n", L + 1, (u64)cur.size(), h, mx);
        if (!quiet) fprintf(stderr, "level %3d -> %3d : frontier %llu  G-hits %llu  max paths %llu\n",
                            L, L + 1, (u64)cur.size(), h, mx);
        if (h) {
            d = L + 1; hits = h;
            dvec sv(cur.size());
            auto z = thrust::copy_if(curv.begin(), curv.end(), cur.begin(), sv.begin(), IsMid{c});
            mids = (u64)(z - sv.begin());
            thrust::host_vector<u64> hv(sv.begin(), sv.begin() + mids);
            for (u64 i = 0; i < mids; i++) {
                unsigned __int128 sq = (unsigned __int128)hv[i] * hv[i];  /* < 2^128: exact */
                if (N + sq < N) sum128ok = false;                         /* carry out of 128 bits */
                N += sq;
            }
            break;
        }
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    u64 H = 2ULL * (u64)d + 1; bool ok = (d >= 0 && H == F);
    printf("p=%d n=%d d=%d H=2d+1=%llu F=%llu %s N=%s midpoints=%llu G=%llu visited=%llu "
           "maxpaths=%llu%s safe64=%s headroom_bits=%.1f sum128=%s time=%.3fs\n", c.P, n, d, H, F, ok ? "MATCH" : "MISMATCH",
           u128s(N).c_str(), mids, hits, visited, maxc, overflow ? " OVERFLOW" : "", safe64 ? "yes" : "NO", headroom, sum128ok ? "ok" : "OVERFLOW", secs);
    if (fc) fclose(fc);
    return ok && !overflow && safe64 && sum128ok ? 0 : 2;
}
