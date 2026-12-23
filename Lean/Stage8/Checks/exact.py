"""Enumerate independent candidates directly, without using the two-block formula."""
from direct import instance
from test import reach, kernel

def enumerate_kernels(rows):
    n = len(rows)
    all_bits = (1<<n)-1
    conflicts = rows[:]
    for v, row in enumerate(rows):
        for w in range(n):
            if row>>w & 1:
                conflicts[w] |= 1<<v
    def search(selected,remaining):
        if kernel(rows,all_bits,selected):
            yield selected
            return  # Absorption makes every proper superset dependent.
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            yield from search(selected|bit,remaining & ~conflicts[bit.bit_length()-1])
    return set(search(0,all_bits))

def check(h):
    graph=instance(h)
    assert enumerate_kernels(reach(graph))==set()
    pivot=3+3*(h-1)+(h-2)
    assert graph[pivot]==[(2,2)]
    graph[pivot]=[(2,0)]
    actual=enumerate_kernels(reach(graph))
    expected={(1<<i)|(1<<j) for i in range(3,3+h-1)
              for j in range(3+2*(h-1),3+3*(h-1))}
    assert actual==expected
    print(f'h={h}  n={len(graph)}  kernels 0 -> {len(actual)}')
if __name__=='__main__':
    if not __debug__: raise SystemExit('Enable assertions')
    for h in [4,5,6,7,8,9,10,12,20,40,100]: check(h)
