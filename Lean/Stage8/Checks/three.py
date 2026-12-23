"""Independent finite checks of the three results. No external libraries."""
from fractions import Fraction
from itertools import combinations
from direct import instance
from test import reach,cycles,proper,kernels,kernel
from additional import undirected

def acyclic(g,removed,directed):
    live=set(range(len(g)))-set(removed)
    if directed:
        adj=[{y for y,_ in row} for row in g]
    else:
        adj=undirected(g)
    while live:
        clear={v for v in live if len(adj[v]&live)<(1 if directed else 2)}
        if not clear:
            return False
        live-=clear
    return True

def verify(h):
    g=instance(h)
    n=len(g)
    adj=undirected(g)
    avg=Fraction(sum(map(len,adj)),n)
    assert n==6*h-7 and sum(map(len,g))==n+5
    assert avg==2+Fraction(10,n)
    for k in range(1,1+(h-4)//2):
        assert 2<avg<2+Fraction(1,k)
    for directed in (False,True):
        assert acyclic(g,{0,1,2},directed)
        if h<=6:
            # Any smaller feedback set would extend to one with two vertices.
            for pair in combinations(range(n),2):
                assert not acyclic(g,pair,directed)
    # P,Q,R are directed cycles on disjoint vertex sets.
    used=set()
    for j in range(3):
        start=3+j*(h-1)
        path=[j]+list(reversed(range(start,start+h-1)))
        assert set(path).isdisjoint(used)
        used.update(path)
        for x,y in zip(path,path[1:]+path[:1]):
            assert y in {v for v,c in g[x]}
    changed=[row.copy() for row in g]
    pivot=3+3*(h-1)+(h-2)
    assert g[pivot]==[(2,2)]
    changed[pivot]=[(2,0)]
    assert undirected(changed)==adj
    assert {col for row in changed for v,col in row}=={0,1,2}
    for graph in (g,changed):
        cs=list(cycles(graph))
        assert len(cs)==6 and all(len(c)==h and proper(c) for c in cs)
    old,new=reach(g),reach(changed)
    assert all(a&b==a for a,b in zip(old,new))
    K=(1<<3)|(1<<(3+2*(h-1)))
    assert not kernel(old,(1<<n)-1,K) and kernel(new,(1<<n)-1,K)
    if h==4:
        assert not kernels(old)
        assert K in kernels(new)
    print(f'h={h} n={n} mean degree={avg} edit={pivot}->2 kernel=(3,{3+2*(h-1)}) passed')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    for h in [4,5,6,7,8,9,10,12,20,40,100]:
        verify(h)
