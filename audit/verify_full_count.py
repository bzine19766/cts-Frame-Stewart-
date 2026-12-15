"""Pass/fail verifier for validation check (V3).

For each small case, a breadth-first search on the FULL n-disc graph counts the
shortest paths from 0^n to g^n directly: no half-search, no midpoints, no sum of
squares. It compares the length with F_p(n) and with H, and the count with N_p(n)
in data/processed/counts_p*.csv (the values reported in the paper).

The search finishes the whole layer before it stops, so every shortest arrival
at the goal is counted. A regression test checks that stopping at the first
discovery of the goal would be wrong: for p=4, n=6 it still gives 17 moves but
only 6 of the 18 solutions.

Run:  python3 -I audit/verify_full_count.py     (exit status 0 = all PASS)
"""
import csv, os, sys
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data", "processed")

@lru_cache(maxsize=None)
def FS(p, n):
    if n == 0: return 0
    if n == 1: return 1
    if p == 3: return 2 ** n - 1
    return min(2 * FS(p, k) + FS(p - 1, n - k) for k in range(1, n))

def full_count(p, n, stop_at_first_discovery=False):
    pw = [p ** i for i in range(n)]
    goal = sum((p - 1) * pw[i] for i in range(n))
    dist, cnt, frontier, d = {0: 0}, {0: 1}, [0], 0
    while frontier and goal not in dist:
        nxt = []
        for idx in frontier:
            dig = [(idx // pw[i]) % p for i in range(n)]
            top = [-1] * p
            for i in range(n - 1, -1, -1): top[dig[i]] = i
            for a in range(p):
                t = top[a]
                if t < 0: continue
                for b in range(p):
                    if b == a or (top[b] >= 0 and top[b] < t): continue
                    j = idx + (b - a) * pw[t]
                    if j not in dist:
                        dist[j] = d + 1; cnt[j] = 0; nxt.append(j)
                    if dist[j] == d + 1:
                        cnt[j] += cnt[idx]
                    if stop_at_first_discovery and j == goal:
                        return dist[goal], cnt[goal]   # deliberately wrong
        frontier = nxt; d += 1
    return dist[goal], cnt[goal]

def reported(p):
    with open(os.path.join(DATA, f"counts_p{p}.csv")) as f:
        return {int(r["disks"]): (int(r["H"]), int(r["N_optimal"])) for r in csv.DictReader(f)}

def main():
    ok = True
    print("p  n    H  F_p(n)  H_paper         N  N_paper  result")
    for p, nmax in [(4, 9), (5, 7), (6, 6)]:
        rep = reported(p)
        for n in range(1, nmax + 1):
            H, N = full_count(p, n)
            Hp, Np = rep[n]
            res = "PASS" if (H == FS(p, n) == Hp and N == Np) else "FAIL"
            ok &= res == "PASS"
            print(f"{p}  {n:<2} {H:>4} {FS(p,n):>7} {Hp:>8} {N:>9} {Np:>8}  {res}")
    H6, N6 = full_count(4, 6, stop_at_first_discovery=True)
    reg = "PASS" if (H6 == 17 and N6 != 18) else "FAIL"
    ok &= reg == "PASS"
    print(f"\nregression: stopping at first discovery, p=4 n=6 gives H={H6}, N={N6} "
          f"(correct N=18): early stop detected -> {reg}")
    print("\nALL PASS" if ok else "\nSOME CHECKS FAILED")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
