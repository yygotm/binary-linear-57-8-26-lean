"""Relaxation for seven coordinates that vanish on a two-dimensional radical.

Enumerates fixed quadratic forms on an abstract length-seven parity-check code,
then scalar weight profiles of four words. It does not form candidate codes.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
import argparse
from fractions import Fraction

from verify import krawtchouk_row


def types():
    for h in range(3, 8):
        a, b = h - 1, 7 - h
        for cross in range(1 << (a * b)):
            counts = Counter()
            for z in range(1 << 6):
                x, y = z & ((1 << a) - 1), z >> a
                wt_x, wt_y = x.bit_count(), y.bit_count()
                q = (wt_x + 1) // 2 + wt_y * (wt_y + 1) // 2
                for i in range(a):
                    if x & (1 << i):
                        q += (y & (cross >> (i * b))).bit_count()
                wt = wt_x + wt_x % 2 + wt_y
                counts[q % 2, wt] += 1
            delta = 4 * sum(n for (q, _), n in counts.items() if q == 0)
            if delta in (112, 144):
                del counts[0, 0]
                yield delta, tuple(sorted(counts.items())), h, cross


def local_rows(excess, multiplicities, max_t):
    seen = set()
    for ts in product(range(max_t + 1), repeat=4):
        if sum(ts) != excess:
            continue
        signs = tuple(
            -2 * sum(t * (-1) ** ((i & j).bit_count() % 2) for j, t in enumerate(ts))
            for i in (1, 2, 3)
        )
        if any(abs(s) > m for s, m in zip(signs, multiplicities)):
            continue
        seen.add((tuple(sorted(ts)), tuple(x * x for x in signs)))
    return sorted(seen)


def fixed_integer_rows(delta, shape, multiplicities, max_t):
    weights = tuple(range(26, 49, 2))
    root = (0,) + tuple(50 - m for m in multiplicities)
    if min(root[1:]) < 28 or max(root[1:]) > (44 if delta == 112 else 40):
        return None
    q0_excess = 4 + sum(n * (wt - 3) for (q, wt), n in shape if q == 0)
    if any(18 * ((w - 26) // 2) > 240 - delta // 2 - 2 * q0_excess for w in root[1:]):
        return None

    columns = []
    for (q, z_weight), _ in shape:
        excess = z_weight - 3 + 2 * q
        for ts, squares in local_rows(excess, multiplicities, max_t):
            cw = tuple(28 - 2 * q + 4 * t for t in ts)
            fp = sum(t % 2 for t in ts)
            columns.append(((q, z_weight), cw, squares, fp))
    row_eq = []
    row_ub = []
    for kind, count in shape:
        row_eq.append(([int(data[0] == kind) for data in columns], count))
    for i, m in enumerate(multiplicities):
        row_eq.append(([squares[i] for _, _, squares, _ in columns], 64 * m - m * m))
    for power, rhs in ((1, 128 * 57), (2, 64 * 57 * 58)):
        row_eq.append(([sum(w**power for w in cw) for _, cw, _, _ in columns], rhs - sum(w**power for w in root)))
    root_t3 = sum(((w - 26) // 2) ** 3 for w in root if w)
    t3 = [sum(((w - 26) // 2) ** 3 for w in cw) for _, cw, _, _ in columns]
    row_ub.append((t3, 6117 - 24 * 11 - root_t3))
    e0 = 1 + sum(((w - 28) // 4) % 2 for w in root[1:])
    row_ub.append(([-fp if not kind[0] else 0 for kind, _, _, fp in columns], e0 - 4))
    row_ub.append(([-fp if kind[0] else 0 for kind, _, _, fp in columns], -4))

    rows = {w: krawtchouk_row(57, w) for w in (0, *weights)}
    sigma = 1 if delta == 144 else -1
    for j in range(3, 58):
        total0 = sum(rows[w][j] for w in root)
        ambient = 64 * total0   # 256 * number of weight-j vectors orthogonal to R
        ordinary = [sum(rows[w][j] for w in cw) for _, cw, _, _ in columns]
        signed = [(-1 if kind[0] else 1) * a for (kind, _, _, _), a in zip(columns, ordinary)]
        row_ub.append(([-a for a in ordinary], total0))
        # Abs( (1/32) S_j^chi - sigma*B_j ) <= M_j - B_j.
        for side in (-1, 1):
            row_ub.append((
                [side * 8 * s + (1 - side * sigma) * v for s, v in zip(signed, ordinary)],
                ambient - (side * 8 + 1 - side * sigma) * total0
            ))
    return row_eq, row_ub, t3, root_t3



def masks_of_pairs(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    return [
        sum(1 << k for k, (i, j) in enumerate(pairs) if z & (1 << i) and z & (1 << j))
        for z in range(1 << n)
    ]


def five_column_types():
    four, five = masks_of_pairs(4), masks_of_pairs(5)
    # Rank four: even-weight image of length five, anisotropic kernel.
    for mask in range(1024):
        labels = []
        for z in range(64):
            y, t = z & 15, z >> 4
            q_y = ((y & (mask & 15)).bit_count() + (four[y] & (mask >> 4)).bit_count()) % 2
            weight = y.bit_count() + y.bit_count() % 2
            labels.append((q_y ^ int(bool(t)), weight))
        if sum(q == 0 for q, _ in labels) == 36:
            yield 4, tuple(labels)
    # Rank five: each unit lift has q=1 and inner product one with
    # the anisotropic kernel vector. The ten off-diagonal entries are free.
    for mask in range(1024):
        labels = []
        for z in range(64):
            y, t = z & 31, z >> 5
            weight = y.bit_count()
            q = (weight + (five[y] & mask).bit_count() + t * (1 - weight % 2)) % 2
            labels.append((q, weight))
        if sum(q == 0 for q, _ in labels) == 36:
            yield 5, tuple(labels)


def hull(excess, q, cap):
    best = {}
    for ts in combinations_with_replacement(range(cap + 1), 4):
        if sum(ts) != excess:
            continue
        moment2 = sum(t * t for t in ts)
        moment3 = sum((2 * t + 1 - q) ** 3 for t in ts)
        best[moment2] = min(moment3, best.get(moment2, moment3))
    boundary = []
    for x, y in sorted(best.items()):
        while len(boundary) >= 2:
            (a, b), (c, d) = boundary[-2:]
            if (y - d) * (c - a) > (d - b) * (x - c):
                break
            boundary.pop()
        boundary.append((x, y))
    return boundary


def root_and_budget(shape, size, multiplicities):
    outside = 57 - size
    radical = tuple(outside - m for m in multiplicities)
    if min(radical) < 28 or max(radical) > 40:
        return None
    root = tuple((w - 28) // 4 for w in radical)
    half = (size - 1) // 2
    groups = [(q, weight - half + 2 * q, number) for (q, weight), number in shape]
    if any(budget < 0 for _, budget, _ in groups):
        return None
    u0 = sum(root) + sum(budget * number for q, budget, number in groups if q == 0)
    if any(18 * (2 * t + 1) > 168 - 2 * u0 for t in root):
        return None
    return root, groups, u0


def cube_bound(root, groups, u0, cap, fixed_high=0):
    """Minimum cube sum in the convex relaxation of the local moments."""
    target = 250 - u0 - sum(t * t for t in root) - 16 * fixed_high
    cost = sum((2 * t + 1) ** 3 for t in root) + 512 * fixed_high
    segments = []
    for q, v, n in groups:
        if fixed_high and (q, v) == (1, 4):
            n -= fixed_high
        if not n:
            continue
        boundary = hull(v, q, cap)
        if not boundary:
            return None
        x, y = boundary[0]
        target -= n * x
        cost += n * y
        for (x0, y0), (x1, y1) in zip(boundary, boundary[1:]):
            segments.append((Fraction(y1 - y0, x1 - x0), n * (x1 - x0)))
    if target < 0:
        return None
    for slope, length in sorted(segments):
        used = min(target, length)
        target -= used
        cost += used * slope
    if target:
        return None
    return (6117 - cost) // 24


def spectral_upper(groups, cap):
    total = 0
    for _, v, n in groups:
        points = hull(v, 0, cap)
        if not points:
            return None
        total += n * (16 * points[-1][0] - 4 * v * v)
    return total


def exact_bounding_cases(size, shapes):
    histogram = Counter()
    for shape in shapes:
        for multis in combinations_with_replacement(range(29), 3):
            if sum(multis) != 57 - size or any((57 - size - m) % 4 for m in multis):
                continue
            instance = root_and_budget(shape, size, multis)
            if instance is None:
                continue
            root, groups, u0 = instance
            upper_b3 = cube_bound(root, groups, u0, 5)
            if upper_b3 is None or upper_b3 < 11:
                histogram["cube"] += 1
                continue
            bound_energy = spectral_upper(groups, 3)
            if upper_b3 <= 22:
                if size == 7:
                    assert upper_b3 <= 19
                assert bound_energy is None or bound_energy < sum(64 * m - m * m for m in multis)
                histogram["short weight cap"] += 1
                continue
            assert size == 5 and upper_b3 <= 28 and multis == (16, 16, 20)
            outer_4 = dict(shape)[1, 4]
            assert outer_4 in (5, 7)
            assert (sum(64 * m - m * m for m in multis) - bound_energy + 95) // 96 == 3
            assert all(
                (upper := cube_bound(root, groups, u0, 3, fixed_high=a)) is None or upper < 23
                for a in range(5, outer_4 + 1)
            )
            histogram["special " + str(outer_4)] += 1
    return histogram


def exact_checks():
    seven = {shape for delta, shape, _, _ in types() if delta == 144}
    five = set()
    spectra = Counter()
    for rank, labels in five_column_types():
        counts = Counter(labels[1:])
        shape = tuple(sorted(counts.items()))
        five.add(shape)
        if rank == 4 and counts[1, 4] == 7:
            values = [(w - 2 + 2 * q) ** 2 for q, w in labels[1:]]
            for d in range(64):
                coefficient = 400 + 4 * sum(
                    v * (-1) ** ((d & z).bit_count() % 2)
                    for z, v in enumerate(values, 1)
                )
                assert coefficient % 128 == 64
            spectra[7] += 1
    assert len(seven) == 10 and len(five) == 6 and spectra[7] == 65
    seven_result = exact_bounding_cases(7, seven)
    five_result = exact_bounding_cases(5, five)
    assert not any(key.startswith("special") for key in seven_result)
    assert five_result["special 5"] == five_result["special 7"] == 1
    print("Exact seven-column rows:", dict(seven_result))
    print("Exact five-column rows:", dict(five_result))
    print("Exact autocorrelation congruences:", dict(spectra))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--short', action='store_true')
    parser.add_argument('--exact', action='store_true')
    args = parser.parse_args()
    if args.exact:
        exact_checks()
        return
    import numpy as np
    from scipy.optimize import linprog

    seen = set()
    counts = Counter()
    for delta, shape, h, cross in types():
        if args.short and delta != 144:
            continue
        if (delta, shape) in seen:
            continue
        seen.add((delta, shape))
        for multis in combinations_with_replacement((6, 10, 14, 18, 22), 3):
            if sum(multis) != 50:
                continue
            fixed = fixed_integer_rows(delta, shape, multis, 3 if args.short else 5)
            if fixed is None:
                continue
            eq, ub, objective, root_t3 = fixed

            def scaled(rows):
                values, rhs = zip(*rows)
                aa, bb = np.array(values, dtype=float), np.array(rhs, dtype=float)
                scales = np.maximum(1, np.maximum(np.max(np.abs(aa), axis=1), np.abs(bb)))
                return aa / scales[:, None], bb / scales

            aa, bb = scaled(ub)
            ee, ff = scaled(eq)
            result = linprog(objective, A_ub=aa, b_ub=bb, A_eq=ee, b_eq=ff, bounds=(0, None), method="highs")
            counts[delta, result.status] += 1
            if result.success:
                print(delta, (h, cross), multis, "relaxed B3 upper", (6117 - root_t3 - result.fun) / 24)
    print("LP status counts:", sorted(counts.items()))


if __name__ == "__main__":
    main()
