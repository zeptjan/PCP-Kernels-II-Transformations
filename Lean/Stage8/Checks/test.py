"""Independent small finite tests. Python 3.10+ and standard library only."""
from itertools import product, permutations
from math import prod

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def kernel(r, a, j):
    return not j & ~a and all(bool(r[i]&j) != bool(j>>i & 1) for i in bits(a))

def kernels(r, a=None):
    if a is None:
        a = (1<<len(r))-1
    return [j for j in range(1<<len(r)) if kernel(r,a,j)]

def relations(n):
    pairs = list(permutations(range(n),2))
    for code in range(1<<len(pairs)):
        r = [0]*n
        for k in bits(code):
            a,b = pairs[k]
            r[a] |= 1<<b
        yield r

def check_blocks():
    # Blocks {0,1}, {2}, {3}. Signatures encode, for every candidate,
    # exactly those endpoint masks on which it is a kernel.
    blocks = [3,4,8]
    lift = [sum(blocks[i] for i in bits(a)) for a in range(8)]
    supp = [sum(1<<i for i,b in enumerate(blocks) if j&b) for j in range(16)]
    tests = [sum(1<<a for a in range(8) if s & a == s and (a^s).bit_count()<=1)
             for s in supp]
    base = [(r,[sum(1<<a for a in range(8) if kernel(r,a,s)) for s in supp])
            for r in relations(3)]
    counts = [0]*4
    for t in relations(4):
        rows = not ((t[0]^t[1]) & 12)
        loc = [kernels(t,b) for b in blocks]
        valid = [all(j&blocks[i] in loc[i] for i in bits(s)) for j,s in enumerate(supp)]
        actual = [sum(1<<a for a in range(8) if kernel(t,lift[a],j)) for j in range(16)]
        pair_checks = [(i,k,kernel(t,blocks[i]|blocks[k],p))
                       for i,k in permutations(range(3),2) for p in loc[k]]
        for r,sig in base:
            expected = [v if ok else 0 for v,ok in zip(sig,valid)]
            law = actual == expected
            short = all((x^y)&m == 0 for x,y,m in zip(actual,expected,tests))
            pair = all(bool(r[i]>>k&1)==ok for i,k,ok in pair_checks)
            assert law == short and (not law or pair) and (not rows or law==pair)
            if law:
                assert len(kernels(t)) == sum(prod(len(loc[i]) for i in bits(k))
                                              for k in kernels(r))
            counts[0]+=1
            counts[1]+=rows
            counts[2]+=law
            counts[3]+=pair and not law
    print("Relation pairs, uniform rows, exact laws, false positives without rows:", *counts)
    assert kernel([4,8,0,0],15,12) and not kernel([0,0,0],7,6)

def adj(n,arcs):
    g = [[] for _ in range(n)]
    for x,y,c in arcs:
        g[x].append((y,c))
    return g

def reach(g):
    r = [0]*len(g)
    for s in range(len(g)):
        def visit(x,seen,last):
            for y,c in g[x]:
                if c != last and not (seen>>y&1):
                    r[s] |= 1<<y
                    visit(y,seen|1<<y,c)
        visit(s,1<<s,None)
    return r

def bounded(g,m):
    # Projected walks with capacity 1 or 2. Stop on first return to the start.
    r = [0]*len(g)
    back = [False]*len(g)
    for s in range(len(g)):
        cap = [min(a,2) for a in m]
        def visit(x,last):
            cap[x]-=1
            for y,c in g[x]:
                if c==last:
                    continue
                if y==s:
                    back[s]=True
                elif cap[y]:
                    r[s] |= 1<<y
                    visit(y,c)
            cap[x]+=1
        visit(s,None)
    return r,back

def cycles(g):
    for s in range(len(g)):
        def visit(x,seen,cols):
            for y,c in g[x]:
                if y==s:
                    yield cols+[c]
                elif y>s and not seen>>y&1:
                    yield from visit(y,seen|1<<y,cols+[c])
        yield from visit(s,1<<s,[])

def proper(c):
    return all(x!=y for x,y in zip(c,c[1:]+c[:1]))

def strong(g):
    for i in range(len(g)):
        b={i}
        for _ in g:
            b |= {y for x in b for y,_ in g[x]}
        if len(b)!=len(g):
            return False
    return True

def clone(g,m):
    f=[i for i,k in enumerate(m) for _ in range(k)]
    return f,[[(b,c) for y,c in g[i] for b,j in enumerate(f) if y==j] for i in f]

def check_clones():
    orig=tests=palette=0
    for n in [2,3]:
        pairs=list(permutations(range(n),2))
        for vals in product([None,0,1,2],repeat=len(pairs)):
            arcs=[(i,j,c) for (i,j),c in zip(pairs,vals) if c is not None]
            g=adj(n,arcs)
            orig+=1
            ok=strong(g) and all(map(proper,cycles(g)))
            clear=[not ({c for x,y,c in arcs if y==i}&{c for y,c in g[i]}) for i in range(n)]
            for m in product(range(1,4), repeat=n):
                if sum(m)>6:
                    continue
                tests+=1
                f,h=clone(g,m)
                r,back=bounded(g,m)
                t=reach(h)
                for a,i in enumerate(f):
                    assert t[a]==sum(1<<b for b,j in enumerate(f)
                                     if a!=b and (back[i] if i==j else (r[i]>>j&1)))
                expected=sum(prod(m[i] if back[i] else 1 for i in bits(k)) for k in kernels(r))
                assert len(kernels(t))==expected
                if ok:
                    palette+=1
                    assert all(map(proper,cycles(h)))==all(k==1 or c for k,c in zip(m,clear))
    print("Original graphs, clone assignments, cycle equivalence checks:",orig,tests,palette)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check_blocks()
    check_clones()
