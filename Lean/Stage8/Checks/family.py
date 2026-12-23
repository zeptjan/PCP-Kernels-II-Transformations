"""Construct the six-chain family and verify it by simple-path enumeration."""
from test import adj, reach, strong, cycles, proper, kernels, bits
from itertools import combinations

names='ABCPQRTUW'
def family(h):
    assert h>=4
    f=[0,1,2]
    edges=[(2,1,1),(1,0,2)]
    def chain(i,j,n,a,b):
        block=max(f)+1
        path=[i]+list(range(len(f),len(f)+n-1))+[j]
        f.extend([block]*(n-1))
        colors=[a]
        for k in range(n-2):
            colors.append(min({0,1,2}-{colors[-1],b}))
        colors.append(b)
        edges.extend(zip(path,path[1:],colors))
    chain(0,0,h,0,1)
    chain(1,1,h,1,2)
    chain(2,2,h,2,1)
    chain(0,1,h-1,0,0)
    chain(1,2,h-1,0,2)
    chain(0,2,h-2,1,0)
    return f,edges

def check(h):
    f,edges=family(h)
    n=len(f)
    assert (n,len(edges))==(6*h-7,6*h-2)
    assert len({frozenset((a,b)) for a,b,c in edges})==len(edges)
    g=adj(n,edges)
    assert strong(g)
    ds=list(cycles(g))
    assert len(ds)==6 and all(len(c)==h and proper(c) for c in ds)
    both=adj(n,edges+[(b,a,c) for a,b,c in edges])
    lengths=[len(c) for c in cycles(both) if len(c)>2]
    assert min(lengths)==h and all(x%2==0 for x in lengths)==(h%2==0)
    t=reach(g)
    rel=[[None]*9 for _ in range(9)]
    for x,y in combinations(range(n),2):
        for a,b in ((x,y),(y,x)):
            val=t[a]>>b&1
            i,j=f[a],f[b]
            if i==j:
                assert val
            else:
                assert rel[i][j] in (None,val)
                rel[i][j]=val
    q=[sum(1<<j for j,e in enumerate(row) if e) for row in rel]
    assert not kernels(q)
    print("h, vertices, arcs, directed cycles, undirected girth, quotient kernels:",
          h,n,len(edges),len(ds),min(lengths),len(kernels(q)))
    return [''.join(names[j] for j in bits(row)) for row in q]

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    q=check(4)
    print(dict(zip(names,q)))
    for h in [5,6,7,8,9,10,12,20,40]:
        assert check(h)==q
