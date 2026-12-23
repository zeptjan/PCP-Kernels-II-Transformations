"""Finite cross-checks for revision 4. Run with assertions enabled."""
from itertools import permutations
import reconstruct as review

if not __debug__:
    raise RuntimeError("Run without -O so assertions are enabled.")


def punctured(rows, skip=None):
    # x belongs to K iff none of its outgoing neighbours belong to K.
    # At a puncture, only independence is required.
    for mask in range(1 << len(rows)):
        for x, row in enumerate(rows):
            if mask & (1 << x):
                if row & mask:
                    break
            elif x != skip and not row & mask:
                break
        else:
            yield mask


def check_relations():
    cases = unsafe = 0
    for n in range(1, 5):
        arcs = list(permutations(range(n), 2))
        for bits in range(1 << len(arcs)):
            rows = [0] * n
            for i, (x, y) in enumerate(arcs):
                if bits & (1 << i):
                    rows[x] |= 1 << y
            old = set(punctured(rows))
            for v in range(n):
                root = 1 << v
                parents = set(punctured(rows, v))
                d = len(parents - old)
                a = sum(bool(K & root) for K in old)
                b = len(old) - a
                for q in (1, 2, 3):
                    fresh = ((1 << q) - 1) << n
                    new = rows.copy()
                    new[v] |= fresh
                    new.extend((fresh ^ (1 << i)) | root for i in range(n, n+q))
                    results = list(punctured(new))
                    restrictions = {K & ((1 << n)-1) for K in results}
                    assert restrictions == parents
                    assert (restrictions == old) == (d == 0)
                    assert len(results) == a + q*(b+d)
                    cases += 1
                    unsafe += d > 0
    print("Attachment cases", cases, "including unsafe", unsafe)


def check_sizes(h, k):
    # Compute actual paths and solve the kernel constraints before using the formula.
    before, after, _ = review.construct(h, k)
    vertices = review.adj(before)
    r0 = review.paths(before)
    r1 = review.paths(after)
    assert not review.kernelpoly(vertices, r0)
    counts = review.kernelpoly(vertices, r1)
    assert counts == review.bysize(h, k)
    assert min(counts) == 1 + (k+2)//2 and max(counts) == k+2
    assert counts[k+2] == (h-1)**2 * (h-2)**k
    assert r0 <= r1 and len(r1-r0) == (2*h-3)*(h-1)
    print("h",h,"k",k,"vertices",len(vertices),"total",sum(counts.values()),
          "by size",dict(sorted(counts.items())))


if __name__ == "__main__":
    check_relations()
    for k in (0, 1, 2, 4, 8, 10, 20):
        check_sizes(4, k)
    for h in (5, 6, 7):
        check_sizes(h, 9)
