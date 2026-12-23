"""A second implementation. Match Lean's backward paint rule and test all subsets for h=4."""
from collections import deque
from itertools import product

def instance(h):
    assert h >= 4
    # Junctions A B C are 0 1 2. Store internal vertices in reverse chain order.
    arcs = [(2,1,1),(1,0,2)]
    n=3
    for src,dst,offset,first,last in [(0,0,2,0,1),(1,1,2,1,2),(2,2,2,2,1),
                                     (0,1,3,0,0),(1,2,3,0,2),(0,2,4,1,0)]:
        k=h-offset
        arcs.append((src,n+k,first))
        arcs.append((n,dst,last))
        ink=last
        for i in range(1,k+1):
            ink=min({0,1,2}-{first,ink})
            arcs.append((n+i,n+i-1,ink))
        assert ink!=first
        n+=k+1
    assert (n,len(arcs))==(6*h-7,6*h-2)
    adj=[[] for _ in range(n)]
    for a,b,c in arcs:
        adj[a].append((b,c))
    return adj

def reachable(adj,start,simple):
    initial=(start,None,1<<start if simple else 0)
    queue=deque([initial])
    seen={initial}
    while queue:
        v,prev,mask=queue.popleft()
        for w,col in adj[v]:
            if col==prev or mask>>w&1:
                continue
            new=(w,col,mask|1<<w if simple else 0)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    return {v for v,_,_ in seen}-{start}

def check(h):
    adj=instance(h)
    n=len(adj)
    R=[reachable(adj,x,True) for x in range(n)]
    W=[reachable(adj,x,False) for x in range(n)]
    assert all(2 in W[x] for x in range(n) if x!=2)
    assert {x for x in range(n) if x!=2 and 2 not in R[x]}==set(range(3,h+2))
    assert all(r<=w for r,w in zip(R,W))
    if h==4:
        count=0
        for selection in product((False,True),repeat=n):
            valid=True
            for i in range(n):
                hits=any(selection[j] for j in R[i])
                if (selection[i] and hits) or (not selection[i] and not hits):
                    valid=False
                    break
            count+=valid
        assert count==0
        print(f'h=4, direct test of {2**n} subsets of all {n} vertices, {count} path kernels')
    print(f'h={h}, every other vertex reaches C by a proper walk, {h-1} fail by simple paths')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    for h in (4,5,6,7,8,9,10,12,20,40):
        check(h)
