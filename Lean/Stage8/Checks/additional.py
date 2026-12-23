"""Extra checks on the actual graphs. Standard library only, run without -O."""
from collections import deque
from itertools import combinations
from direct import instance

def distance(g,start,respect):
    q=deque([(start,None,0)])
    seen=set()
    while q:
        v,last,n=q.popleft()
        if v==2:
            return n
        if (v,last) in seen:
            continue
        seen.add((v,last))
        for w,c in g[v]:
            if not respect or c!=last:
                q.append((w,c,n+1))

def once(g,start):
    # Only vertex A (0) may be visited twice.
    q=[(start,None,1<<start,False)]
    while q:
        v,last,mask,extra=q.pop()
        if v==2:
            return True
        for w,c in g[v]:
            if c==last:
                continue
            again=bool((mask>>w)&1)
            if again and (w!=0 or extra):
                continue
            q.append((w,c,mask|1<<w,extra or again))
    return False

def undirected(g):
    a=[set() for _ in g]
    for v,row in enumerate(g):
        for w,_ in row:
            assert v!=w and w not in a[v]
            a[v].add(w)
            a[w].add(v)
    return a

def girth(a):
    # Shortest bypass for each individual undirected edge.
    best=len(a)+1
    for u,row in enumerate(a):
        for v in row:
            if v>u:
                continue
            seen={u}
            q=deque([(u,0)])
            while q:
                x,n=q.popleft()
                if x==v:
                    best=min(best,n+1)
                    break
                for y in a[x]:
                    if y not in seen and (x,y)!=(u,v):
                        seen.add(y)
                        q.append((y,n+1))
    return best

def width(a):
    a={x:set(neighbors) for x,neighbors in enumerate(a)}
    width=0
    while a:
        x=min(a,key=lambda v:len(a[v]))
        N=a.pop(x)
        width=max(width,len(N))
        for v in N:
            a[v].remove(x)
            a[v].update(N-{v})
    return width

def embedding(a,h):
    # Cyclic neighbour orders on a connected graph. Count orbits of the
    # face permutation and verify Euler characteristic 2.
    pos=3
    ends=[]
    for length in [h,h,h,h-1,h-1,h-2]:
        ends.append((pos+length-2,pos))
        pos+=length-1
    P,Q,R,T,U,W=ends
    rot=[sorted(neigh) for neigh in a]
    rot[0]=[*P,1,T[0],W[0]]
    rot[1]=[*Q,T[1],0,2,U[0]]
    rot[2]=[*R,U[1],1,W[1]]
    assert all(len(r)==len(nb) and set(r)==nb for r,nb in zip(rot,a))
    darts={(u,v) for u,r in enumerate(rot) for v in r}
    edges=len(darts)//2
    faces=0
    while darts:
        start=next(iter(darts))
        u,v=start
        faces+=1
        while True:
            darts.remove((u,v))
            at=rot[v]
            u,v=v,at[(at.index(u)+1)%len(at)]
            if (u,v)==start:
                break
    assert len(a)-edges+faces==2, (faces,edges)
    return faces

def induced_test(g,h):
    # Recompute paths inside each induced graph and try all selections.
    checked=0
    for size in range(h):
        for vertices in combinations(range(len(g)),size):
            rows=[]
            for source in vertices:
                row=0
                stack=[(source,None,{source})]
                while stack:
                    u,previous,seen=stack.pop()
                    for v,c in g[u]:
                        if v in vertices and v not in seen and c!=previous:
                            row|=1<<vertices.index(v)
                            stack.append((v,c,seen|{v}))
                rows.append(row)
            assert any(all(bool(k>>i&1)!=bool(k&row) for i,row in enumerate(rows))
                       for k in range(1<<size))
            checked+=1
    return checked

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled')
    for h in [4,5,6,7,8,9,10,12,20,40,100]:
        g=instance(h)
        assert all(once(g,x) for x in range(len(g)) if x!=2)
        assert distance(g,3,False)==h-1 and distance(g,3,True)==2*h-1
        a=undirected(g)
        assert girth(a)==h and width(a)==2
        faces=embedding(a,h)
        print(f'h={h} n={len(a)} faces={faces} distances={h-1},{2*h-1} all checks passed')
        if h<=6:
            print('  Induced subgraphs checked:',induced_test(g,h))
