# Generate TikZ code for the 3-peg Hanoi graphs (n=1,2,3): Sierpinski layout,
# vertices coloured by BFS level from 0^n, optimal path to 2^n highlighted.
import math, itertools
from collections import deque
V = {0: (0.0, 0.0), 1: (1.0, 0.0), 2: (0.5, math.sqrt(3) / 2)}
def pos(w):                        # w = (largest disc peg, ..., smallest disc peg)
    n = len(w); x = y = 0.0; perm = {0: 0, 1: 1, 2: 2}
    for k, d in enumerate(w):
        c = perm[d]; s = 2 ** (n - 1 - k)
        x += s * V[c][0]; y += s * V[c][1]
        a, b = [q for q in (0, 1, 2) if q != c]          # swap the two other corners
        perm = {key: (b if val == a else a if val == b else val) for key, val in perm.items()}
    return x, y
def moves(w):                      # w largest-first
    n = len(w); top = {}
    for i in range(n):             # i=0 largest; smallest overrides
        top[w[i]] = i
    for a, i in top.items():
        for b in range(3):
            if b == a: continue
            if b in top and top[b] > i: continue          # top of b is smaller (larger index)
            v = list(w); v[i] = b; yield tuple(v)
def tikz(n, scale, label, path_to=2):
    states = list(itertools.product(range(3), repeat=n))
    start = (0,) * n; goal = (path_to,) * n
    dist = {start: 0}; par = {}; q = deque([start])
    while q:
        c = q.popleft()
        for e in moves(c):
            if e not in dist: dist[e] = dist[c] + 1; par[e] = c; q.append(e)
    path = [goal]
    while path[-1] != start: path.append(par[path[-1]])
    pe = {frozenset(e) for e in zip(path, path[1:])}
    maxd = max(dist.values())
    out = []
    edges = {frozenset((a, b)) for a in states for b in moves(a)}
    for e in edges:
        a, b = tuple(e); (x1, y1), (x2, y2) = pos(a), pos(b)
        assert abs(math.hypot(x1 - x2, y1 - y2) - 1) < 1e-9, (a, b)
        if e in pe: continue
        out.append(f"\\draw[black!35,line width=0.5pt] ({x1*scale:.3f},{y1*scale:.3f}) -- ({x2*scale:.3f},{y2*scale:.3f});")
    for e in pe:
        a, b = tuple(e); (x1, y1), (x2, y2) = pos(a), pos(b)
        out.append(f"\\draw[ctsorange,line width=2.2pt] ({x1*scale:.3f},{y1*scale:.3f}) -- ({x2*scale:.3f},{y2*scale:.3f});")
    r = {1: 0.40, 2: 0.40, 3: 0.17}[n]
    for s in states:
        x, y = pos(s); lv = dist[s]
        col = f"cts!{int(12 + 78 * lv / maxd)}!ctsteal!25"
        txt = "".join(map(str, s)) if label else ""
        li = lv*7//max(maxd,1); tc = "white" if li >= 5 else "black"
        out.append(f"\\node[circle,draw=black!60,fill={{lvl{li}}},text={tc},inner sep=0pt,minimum size={r}cm,font=\\scriptsize\\sffamily] at ({x*scale:.3f},{y*scale:.3f}) {{{txt}}};")
    return "\n".join(out), maxd, len(path) - 1, dist
for n, sc, lab in ((1, 1.7, True), (2, 1.25, True), (3, 0.62, False)):
    code, maxd, plen, dist = tikz(n, sc, lab)
    open(f"fig/graph_n{n}.tex", "w").write(code)
    lv = {}
    for s, d in dist.items(): lv.setdefault(d, []).append(''.join(map(str, s)))
    print(n, "eccentricity", maxd, "optimal", plen, "levels", {k: len(v) for k, v in sorted(lv.items())})
    if n == 2: print(sorted(lv.items()))

# layered DAG for n = 2: columns by level, kept edges (level +1) solid with counts, dropped dashed
n = 2
start = (0, 0); dist = {start: 0}; q = deque([start])
while q:
    c = q.popleft()
    for e in moves(c):
        if e not in dist: dist[e] = dist[c] + 1; q.append(e)
levels = {}
for s, d in sorted(dist.items(), key=lambda t: (t[1], t[0])): levels.setdefault(d, []).append(s)
cnt = {start: 1}
for d in range(1, max(levels) + 1):
    for s in levels[d]:
        cnt[s] = sum(cnt[t] for t in moves(s) if dist[t] == d - 1)
P = {}
for d, ss in levels.items():
    for i, s in enumerate(ss):
        P[s] = (2.8 * d, -1.3 * i + 0.65 * (len(ss) - 1))
out = []
for s_, (x, y) in P.items():
    w = ''.join(map(str, s_)); li = dist[s_]*7//3; tc = "white" if li >= 5 else "black"
    out.append(f"\\node[draw=cts,fill=lvl{li},text={tc},rounded corners=2pt,font=\\small\\sffamily,align=center,minimum width=9mm,inner sep=2pt] (v{w}) at ({x:.2f},{y:.2f}) {{{w}\\\\[-2pt]{{\\tiny $c={cnt[s_]}$}}}};")
done = set()
for a_ in P:
    for b_ in moves(a_):
        e = frozenset((a_, b_))
        if e in done: continue
        done.add(e)
        if abs(dist[a_] - dist[b_]) == 1:
            if dist[a_] > dist[b_]: a_, b_ = b_, a_
            out.append(f"\\draw[-{{Stealth[length=2mm]}},cts,line width=0.9pt] (v{''.join(map(str,a_))}) -- (v{''.join(map(str,b_))});")
        else:
            out.append(f"\\draw[black!40,dashed,line width=0.6pt] (v{''.join(map(str,a_))}.east) to[out=0,in=0,looseness=1.6] (v{''.join(map(str,b_))}.east);")
for d in levels:
    out.append(f"\\node[font=\\small\\sffamily,cts] at ({2.8*d:.2f},2.75) {{$\\mathcal{{L}}_{d}$}};")
open("fig/layered_n2.tex", "w").write("\n".join(out))
print("counts", {''.join(map(str, s_)): c for s_, c in cnt.items()})
