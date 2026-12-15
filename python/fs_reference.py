#!/usr/bin/env python3
"""
Reference tools for the Frame-Stewart experiments (pure Python, no GPU).

  1. fs_table(p, n)        Frame-Stewart numbers F_p(0..n) by dynamic programming.
  2. fs_moves(p, n)        The Frame-Stewart execution as (disk, dest) labels; it is
                           replayed on the physical CTS T_p to check legality, that it
                           ends at c*, and that it visits no configuration twice
                           (the hypothesis of lecture §28.3).
  3. full_distance(p, n)   Exact d(c0, c*) by plain BFS over all p^n configurations
                           of the physical CTS (independent of the half-search theorem).
  4. half_distance(p, n)   d = min distance from c0 (n-1 disks on peg 0) to the set
                           G = {no small disk on peg 0, and some other peg empty};
                           the theorem gives H_p(n) = 2d + 1.

Running this file checks 2. and that (3) == 2*(4)+1 == F_p(n) for tiny n.
Configurations are tuples: c[i] = peg of disk i (disk 0 is the smallest).
"""
from collections import deque
from functools import lru_cache
import sys


@lru_cache(maxsize=None)
def F(p, n):
    if n == 0:
        return 0
    if p == 3:
        return 2 ** n - 1
    if n == 1:
        return 1
    return min(2 * F(p, k) + F(p - 1, n - k) for k in range(1, n))


def fs_table(p, n):
    return [F(p, i) for i in range(n + 1)]


def best_k(p, n):
    return min(range(1, n), key=lambda k: 2 * F(p, k) + F(p - 1, n - k))


def fs_moves(p, n, src=0, dst=None):
    """Labels (disk, destination) of the recursive Frame-Stewart execution."""
    if dst is None:
        dst = p - 1
    out = []

    def rec(lo, hi, s, t, pegs):          # move disks lo..hi-1 from s to t
        m = hi - lo
        if m == 0:
            return
        if m == 1:
            out.append((lo, t))
            return
        q = len(pegs)
        if q == 3:
            aux = next(x for x in pegs if x not in (s, t))
            rec(lo, hi - 1, s, aux, pegs)
            out.append((hi - 1, t))
            rec(lo, hi - 1, aux, t, pegs)
            return
        k = best_k(q, m)
        aux = next(x for x in pegs if x not in (s, t))
        rec(lo, lo + k, s, aux, pegs)
        rec(lo + k, hi, s, t, tuple(x for x in pegs if x != aux))
        rec(lo, lo + k, aux, t, pegs)

    rec(0, n, src, dst, tuple(range(p)))
    return out


def enabled(c, p):
    """Physical enabled labels: (disk, dest) with disk on top and dest legal."""
    top = [None] * p
    for d in range(len(c) - 1, -1, -1):   # smallest disk ends up as top
        top[c[d]] = d
    for a in range(p):
        t = top[a]
        if t is None:
            continue
        for b in range(p):
            if b != a and (top[b] is None or top[b] > t):
                yield (t, b)


def step(c, lab):
    d, b = lab
    c = list(c)
    c[d] = b
    return tuple(c)


def replay(p, n, moves):
    c = (0,) * n
    seen = {c}
    for lab in moves:
        assert lab in set(enabled(c, p)), f"illegal move {lab} at {c}"
        c = step(c, lab)
        assert c not in seen, "repeated configuration"
        seen.add(c)
    assert c == (p - 1,) * n, "did not reach goal"
    return len(moves)


def full_distance(p, n):
    start, goal = (0,) * n, (p - 1,) * n
    dist = {start: 0}
    q = deque([start])
    while q:
        c = q.popleft()
        if c == goal:
            return dist[c]
        for lab in enabled(c, p):
            e = step(c, lab)
            if e not in dist:
                dist[e] = dist[c] + 1
                q.append(e)


def in_G(c, p):
    return 0 not in c and len(set(c)) <= p - 2


def half_distance(p, n):
    m = n - 1
    start = (0,) * m
    if in_G(start, p):
        return 0
    dist = {start: 0}
    q = deque([start])
    while q:
        c = q.popleft()
        for lab in enabled(c, p):
            e = step(c, lab)
            if e not in dist:
                dist[e] = dist[c] + 1
                if in_G(e, p):
                    return dist[e]
                q.append(e)


if __name__ == "__main__":
    ok = True
    for p in (3, 4, 5, 6):
        print(f"p={p}  F_p(1..20) =", fs_table(p, 20)[1:])
    for p, nmax in ((3, 8), (4, 9), (5, 7), (6, 6)):
        for n in range(1, nmax + 1):
            L = replay(p, n, fs_moves(p, n))
            fd = full_distance(p, n)
            hd = half_distance(p, n)
            good = (L == F(p, n) == fd == 2 * hd + 1)
            ok &= good
            print(f"p={p} n={n:2d}  FS-exec={L:4d}  F={F(p,n):4d}  "
                  f"fullBFS={fd:4d}  2d+1={2*hd+1:4d}  {'OK' if good else 'MISMATCH'}")
    print("ALL OK" if ok else "FAILURES")
    sys.exit(0 if ok else 1)
