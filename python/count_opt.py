# Number of optimal solutions (perfect -> perfect) via the half-search:
# N(n) = sum over midpoint states s at depth d with pegs 0 and goal empty of c(s)^2,
# c(s) = number of shortest paths from "all n-1 disks on peg 0" to s.
import sys
def count(p, n):
    m = n - 1; goal = p - 1
    if m == 0: return 1, 0
    pw = [p**i for i in range(m + 1)]
    cur = {0: 1}; seen = {0}; depth = 0
    while True:
        nxt = {}
        for idx, c in cur.items():
            dig = [(idx // pw[i]) % p for i in range(m)]
            top = [-1] * p
            for i in range(m - 1, -1, -1): top[dig[i]] = i
            for a in range(p):
                t = top[a]
                if t < 0: continue
                for b in range(p):
                    if b == a or (top[b] >= 0 and top[b] < t): continue
                    ni = idx + (b - a) * pw[t]
                    if ni in seen: continue
                    nxt[ni] = nxt.get(ni, 0) + c
        depth += 1; seen.update(nxt); cur = nxt
        tot = 0
        for idx, c in cur.items():
            dig = [(idx // pw[i]) % p for i in range(m)]
            if 0 not in dig and goal not in dig: tot += c * c
        if tot: return tot, depth
p = int(sys.argv[1]); N = int(sys.argv[2])
n0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1
for n in range(n0, N + 1): print(p, n, *count(p, n), flush=True)
