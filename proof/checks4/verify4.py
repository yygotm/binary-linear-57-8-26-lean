"""Exact scalar spectra for the even [30,6,>=14] residual (proof4, section 2)."""
from math import comb
from time import perf_counter


def krawtchouk(n, w, j):
    return sum((-1)**i * comb(w, i) * comb(n-w, j-i)
               for i in range(max(0, j-n+w), min(w, j) + 1))


def profiles():
    weights = (16, 20, 24, 28, 30)
    costs = tuple((w - 14) // 2 for w in weights)
    poly = {w: [krawtchouk(30, w, j) for j in range(31)]
            for w in (0, 14, *weights)}

    def visit(i, left, counts):
        if i < len(weights):
            for count in range(left // costs[i] + 1):
                yield from visit(i+1, left-count*costs[i], counts+[count])
            return
        if left:
            return
        a = {0: 1, 14: 63-sum(counts), **dict(zip(weights, counts))}
        if a[14] < 0 or a[24]+a[28]+a[30] > 1:
            return
        if a[30] and any(a.get(30-w, 0) != count for w, count in a.items()):
            return
        if a[14]+a[30] not in (0, 16, 24, 28, 32, 36, 40, 48):
            return
        transform = [sum(count*poly[w][j] for w,count in a.items()) for j in range(31)]
        if all(value >= 0 and value % 64 == 0 for value in transform):
            yield tuple(a[w] for w in (14, *weights))

    yield from visit(0, 39, [])


def main():
    started = perf_counter()
    rows = sorted(profiles(), reverse=True)
    assert len(rows) == len(set(rows)) == 8
    print("A14 A16 A20 A24 A28 A30")
    for row in rows:
        print(*row)
    remaining = [r for r in rows if not (r[3] or r[4])]
    assert {(r[0],r[2],r[-1]) for r in remaining} == {(48,12,0),(40,8,0),(31,0,1)}
    for a14, size, radical in ((48,12,4),(40,8,2)):
        off = 64 - 2**(6-radical)
        assert 16*off > 64*size
        print("Parseval", a14, 16*off, ">", 64*size)
    print("survivor: 1+31 z^14+31 z^16+z^30")
    print("seconds:", round(perf_counter()-started, 4))


if __name__ == "__main__":
    main()

