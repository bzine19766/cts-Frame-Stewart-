"""Finite checks of the claims added after JW's review of 14 Dec 2026 (Sec. 4 and the parity item).
Plain breadth-first search from the move rules; no part of the paper's search code is used."""
from collections import deque

def moves(s, p, allow):
    top = {}
    for d in range(len(s) - 1, -1, -1):
        top[s[d]] = d
    for X, d in top.items():
        for Y in range(p):
            if Y == X or (Y in top and top[Y] < d) or not allow(d + 1, Y):
                continue
            yield s[:d] + (Y,) + s[d + 1:]

def bfs(start, p, allow):
    dist, cnt, q = {start: 0}, {start: 1}, deque([start])
    while q:
        u = q.popleft()
        for v in moves(u, p, allow):
            if v not in dist:
                dist[v], cnt[v] = dist[u] + 1, cnt[u]; q.append(v)
            elif dist[v] == dist[u] + 1:
                cnt[v] += cnt[u]
    return dist, cnt

free = lambda d, Y: True
par = lambda d, Y: Y in (0, 3) or (Y == 1 and d % 2) or (Y == 2 and d % 2 == 0)

# Parity-constrained puzzle, p=4, n=5 (pegs 0,3 neutral; 1 odd only; 2 even only)
dist, cnt = bfs((0,) * 5, 4, par)
print("parity: H =", dist[(3,) * 5], "N =", cnt[(3,) * 5])                       # 15, 9
dm, cm = bfs((0,) * 4, 4, par)
inG = lambda s: 0 not in s and any(Y not in s and par(5, Y) for Y in (1, 2, 3))
inM = lambda s: 0 not in s and 3 not in s
DG = min(d for s, d in dm.items() if inG(s)); DM = min(d for s, d in dm.items() if inM(s))
print("D_G =", DG, "D_M =", DM,                                                  # 6, 7
      "sum c^2 at D_M =", sum(cm[s] ** 2 for s, d in dm.items() if d == DM and inM(s)))  # 9

# Remark 4.8: p=4, n=2: three G_1 states at level 1, two in M_1
d1, _ = bfs((0,), 4, free)
G1 = [s for s, d in d1.items() if 0 not in s]
print("p=4,n=2: |G|=", len(G1), "|M|=", sum(3 not in s for s in G1))              # 3, 2

# Truncation limit: p=4, five small discs stop at level 8; four-disc level 9 has 6 states
d4, _ = bfs((0,) * 4, 4, free); d5, _ = bfs((0,) * 5, 4, free)
gm = lambda s: 0 not in s and any(Y not in s for Y in (1, 2, 3))
D5 = min(d for s, d in d5.items() if gm(s))
print("D_4(5) =", D5, "| four-disc level", D5 + 1, "size:", sum(d == D5 + 1 for d in d4.values()))  # 8, 6
