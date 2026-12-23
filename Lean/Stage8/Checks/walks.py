"""Check equality of positive walk relations (including the diagonal), and compare actual kernel sets on smaller inputs."""
from direct import instance
from chain import extend
from exact import enumerate_kernels
from test import reach
def totals(h,k,a,b):
    for _ in range(k):
        a,b=b,a+(h-2)*b
    return a+b


def walks(graph):
    result=[]
    for src in range(len(graph)):
        states=set()
        stack=[(src,None)]
        row=0
        while stack:
            x,last=stack.pop()
            for y,c in graph[x]:
                if c!=last and (y,c) not in states:
                    row|=1<<y
                    states.add((y,c))
                    stack.append((y,c))
        result.append(row)
    return result

def walk_sets(rows):
    return enumerate_kernels([r & ~(1<<i) for i,r in enumerate(rows)])

def check(h,kmax,small):
    g=instance(h)
    new=instance(h)
    v=3+3*(h-1)-1
    b=g[v][0][1]
    pivot=3+3*(h-1)+(h-2)
    assert g[pivot]==[(2,2)]
    new[pivot]=[(2,0)]
    for k in range(kmax+1):
        if not small and k not in (0,kmax//2,kmax):
            v0=extend(g,v,h,b)
            v=extend(new,v,h,b)
            assert v0==v
            continue
        before,after=walks(g),walks(new)
        assert before==after
        n=len(g)
        if small:
            a=walk_sets(before)
            assert a==walk_sets(after)
            p,q=reach(g),reach(new)
            assert sum((x^y).bit_count() for x,y in zip(p,q))==(2*h-3)*(h-1)
            x,y=enumerate_kernels(p),enumerate_kernels(q)
            assert not x and y
            assert not (a & y)
            assert len(a)==totals(h,k,1,h-1)
            assert len(y)==totals(h,k,h-1,(h-1)*(h-2))
            print(h,k,n,'walk kernels',len(a),'same sets, path counts',len(x),len(y),'common',len(a&y), flush=True)
        else:
            print(h,k,n,'same positive walk relation', flush=True)
        if k<kmax:
            v0=extend(g,v,h,b)
            v=extend(new,v,h,b)
            assert v0==v

if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable Python assertions')
    for h,k in [(4,8),(5,4),(6,4),(7,3),(8,3)]:check(h,k,True)
    for h,k in [(4,40),(9,20),(12,20),(20,10),(50,8)]:check(h,k,False)
