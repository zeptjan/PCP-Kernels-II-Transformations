"""Enumerate the actual kernels on both sides of a one-arc edit."""
from direct import instance
from test import reach, cycles, proper, strong
from exact import enumerate_kernels

def extend(g,v,h,beta):
    assert g[v][0][1]==beta and len(g[v])==1
    assert [c for row in g for y,c in row if y==v]==[2]
    n=len(g)
    path=[v]+list(range(n,n+h-1))+[v]
    colors=[2,beta]
    for _ in range(h-3):
        colors.append(min({0,1,2}-{colors[-1],beta}))
    colors.append(beta)
    assert len(colors)==h and proper(colors)
    g.extend([] for _ in range(h-1))
    for x,y,c in zip(path,path[1:],colors):
        g[x].append((y,c))
    return n

def verify(h,limit):
    g=instance(h)
    v=3+3*(h-1)-1
    beta=g[v][0][1]
    pivot=3+3*(h-1)+(h-2)
    old=instance(h)
    assert g[pivot]==[(2,2)]
    g[pivot]=[(2,0)]
    a,b=h-1,(h-1)*(h-2)
    for k in range(limit+1):
        assert [(x,r,s) for x,(r,s) in enumerate(zip(old,g)) if r!=s]==[(pivot,[(2,2)],[(2,0)])]
        for graph in (old,g):
            cs=list(cycles(graph))
            assert strong(graph) and len(cs)==6+k and all(len(c)==h and proper(c) for c in cs)
        r0,r1=reach(old),reach(g)
        delta={(x,y) for x,(a0,a1) in enumerate(zip(r0,r1)) for y in range(len(g)) if ((a0^a1)>>y)&1}
        sources=set(range(3+h-1,3+2*(h-1)))|set(range(pivot,pivot+h-2))
        targets=range(3+2*(h-1),3+3*(h-1))
        assert delta=={(x,y) for x in sources for y in targets}
        assert len(delta)==(2*h-3)*(h-1)
        if k==0: base_delta=delta
        assert delta==base_delta
        assert all(not left&~right for left,right in zip(r0,r1))
        assert not enumerate_kernels(r0)
        sol=enumerate_kernels(r1)
        actual=sum((s>>v)&1 for s in sol)
        assert (actual,len(sol)-actual)==(a,b)
        print(f'h={h} k={k} n={len(g)} changed_pairs={len(delta)} before=0 after={len(sol)} including={a} omitting={b}',flush=True)
        if k<limit:
            assert extend(old,v,h,beta)==len(g)
            v=extend(g,v,h,beta)
            a,b=b,a+(h-2)*b

if __name__=='__main__':
    if not __debug__: raise SystemExit("Enable Python assertions.")
    for h,limit in [(4,8),(5,4),(6,4),(7,3),(8,3)]:
        verify(h,limit)
