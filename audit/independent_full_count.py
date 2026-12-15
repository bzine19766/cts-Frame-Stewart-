# Independent check of the counting theorem (no half-search, no midpoints):
# BFS on the FULL n-disc graph from 0^n, counting shortest paths to g^n.
# Run: python3 independent_full_count.py   (p=4 n<=9, p=5 n<=7, p=6 n<=6 take a few seconds)
import sys
def full_count(p, n):
    pw=[p**i for i in range(n)]; goal=sum((p-1)*pw[i] for i in range(n))
    dist={0:0}; cnt={0:1}; frontier=[0]; d=0
    while frontier and goal not in dist:
        nxt=[]
        for idx in frontier:
            dig=[(idx//pw[i])%p for i in range(n)]; top=[-1]*p
            for i in range(n-1,-1,-1): top[dig[i]]=i
            for a in range(p):
                t=top[a]
                if t<0: continue
                for b in range(p):
                    if b==a or (top[b]>=0 and top[b]<t): continue
                    j=idx+(b-a)*pw[t]
                    if j not in dist: dist[j]=d+1; cnt[j]=0; nxt.append(j)
                    if dist[j]==d+1: cnt[j]+=cnt[idx]
        frontier=nxt; d+=1
    return dist[goal], cnt[goal]
if __name__=="__main__":
    for p,nmax in [(4,9),(5,7),(6,6)]:
        for n in range(1,nmax+1):
            H,N=full_count(p,n); print(f"p={p} n={n} H={H} N={N}")
