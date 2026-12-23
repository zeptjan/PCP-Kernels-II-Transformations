"""Finite checks of the comparison with Galeana-Sanchez and Rojas-Monroy.
Run with Python 3.10+. Original vertices are 0,...,n-1. Arc i gets ID n+i.
"""
def operations(n, arcs):
    labelled = list(enumerate(arcs, n))
    q = [(u, i, c) for i, (u, v, c) in labelled]
    q += [(i, v, c) for i, (u, v, c) in labelled]
    q += [(i, j, d) for i, (_, v, _) in labelled
          for j, (x, _, d) in labelled if v == x]
    return [(n, arcs), (n + len(arcs), q), (n + len(arcs), q + arcs)]


def kernels(n, arcs, mono=False):
    out = [[] for _ in range(n)]
    for u, v, c in arcs:
        out[u].append((v, c))
    destinations = [0] * n
    for s in range(n):
        stack = [(s, None, 1 << s)]
        while stack:
            u, previous, used = stack.pop()
            for v, c in out[u]:
                if used & (1 << v):
                    continue
                if previous is not None and ((previous == c) != mono):
                    continue
                destinations[s] |= 1 << v
                stack.append((v, c, used | (1 << v)))
    # Exactly the vertices outside the chosen set must reach it.
    return {mask for mask in range(1 << n)
            if all(bool(mask & (1 << v)) != bool(mask & row)
                   for v, row in enumerate(destinations))}


if __name__ == '__main__':
    edge = operations(2, [(0, 1, 0)])
    assert [kernels(*g) for g in edge] == [{2}, {3}, {2}]
    assert [kernels(*g, mono=True) for g in edge] == [{2}, {2}, {2}]
    print('Single arc | proper kernels {v}, {u,v}, {v} | monochromatic {v} in all three')
    print('Proper directed cycles | n | D | Q | T | monochromatic counts')
    for n in range(3, 10):
        arcs = [(i, (i + 1) % n, 2 if n % 2 and i == n-1 else i % 2)
                for i in range(n)]
        graphs = operations(n, arcs)
        old = {1 << i for i in range(n)}
        new = {1 << i for i in range(n, 2*n)}
        pc = [kernels(*g) for g in graphs]
        assert pc == [old, {(1 << n)-1} | new, old | new]
        one = [kernels(*g, mono=True) for g in graphs]
        assert one[0] == one[1] == one[2]
        print('cycle', n, *map(len, pc), '|', *map(len, one))
