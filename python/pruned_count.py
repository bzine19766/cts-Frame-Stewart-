# Budget-indexed, heuristic-pruned layered CTS for the half problem.
# Keeps (sigma, t) only if t + h(sigma) <= B. h = sum of exact distances to the
# target set in disjoint disc groups (additive pattern databases). Checks that
# D and the count N are unchanged and reports how many configurations survive.
import sys
from collections import deque
from fs_reference import F
p, n = int(sys.argv[1]), int(sys.argv[2])
groups = [list(map(int, g.split(','))) for g in sys.argv[3:]]   # 0-based disc indices of the m=n-1 small discs
m = n - 1; goal = p - 1
B = (F(p, n) - 1) // 2                       # budget = Frame-Stewart half length

def succ(c):
    top = [-1] * p
    for i in range(len(c) - 1, -1, -1): top[c[i]] = i
    for a in range(p):
        t = top[a]
        if t < 0: continue
        for b in range(p):
            if b != a and (top[b] < 0 or top[b] > t):
                l = list(c); l[t] = b; yield tuple(l)

def inG(c): return 0 not in c and len(set(c)) <= p - 2

def pdb(k):     # exact distance to G in the k-disc system (multi-source BFS)
    from itertools import product
    dist = {}; q = deque()
    for c in product(range(p), repeat=k):
        if inG(c): dist[c] = 0; q.append(c)
    while q:
        c = q.popleft()
        for e in succ(c):
            if e not in dist: dist[e] = dist[c] + 1; q.append(e)
    return dist

tabs = [pdb(len(g)) for g in groups]
def h(c): return sum(t[tuple(c[i] for i in g)] for t, g in zip(tabs, groups))

def search(prune):
    start = (0,) * m; cur = {start: 1}; seen = {start}; visited = 1; L = 0
    while cur:
        nxt = {}
        for c, w in cur.items():
            for e in succ(c):
                if e in seen: continue
                if prune and L + 1 + h(e) > B: continue
                nxt[e] = nxt.get(e, 0) + w
        L += 1; seen.update(nxt); cur = nxt; visited += len(nxt)
        hit = [c for c in cur if inG(c)]
        if hit:
            N = sum(w * w for c, w in cur.items() if 0 not in c and goal not in c)
            return L, N, visited
    return None
d0, N0, v0 = search(False)
d1, N1, v1 = search(True)
print(f"p={p} n={n} budget B={B}  groups={[len(g) for g in groups]}  h(start)={h((0,)*m)}")
print(f"  plain layered CTS : D={d0} N={N0} visited={v0}")
print(f"  budget + pruning  : D={d1} N={N1} visited={v1}  ({100*v1/v0:.1f}% of plain)  exact={d0==d1 and N0==N1}")
