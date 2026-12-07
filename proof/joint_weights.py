"""Exploratory LP for weight triples, not a nonexistence certificate.

A variable records a number of two-dimensional subcodes having an unordered
triple of nonzero weights. No actual subcodes are generated.
"""
import argparse
from itertools import combinations_with_replacement, permutations, product
from math import comb
from fractions import Fraction

from verify import krawtchouk_row


N = 57
WEIGHTS = tuple(range(26, 49, 2))
BRANCHES = ((96, 4), (112, 2), (120, 0), (128, 2), (128, 4), (136, 0), (144, 2))
W_INDEX = {w: index for index, w in enumerate(WEIGHTS)}


def griesmer(k, d):
    return sum((d + (1 << i) - 1) // (1 << i) for i in range(k))


def line_types():
    for triple in combinations_with_replacement(WEIGHTS, 3):
        support = sum(triple) // 2
        if support > N:
            continue
        if support < 52 and N - support < griesmer(6, 26 - support // 2):
            continue
        yield triple


def compositions_upto(cap):
    indices = []
    for degree in range(cap + 1):
        for u in range(degree + 1):
            for v in range(degree - u + 1):
                indices.append((u, v, degree - u - v))
    return indices


def joint_transform(n, composition, cap, indices):
    """Coefficients through total degree cap in the joint MacWilliams image."""
    lookup = {degree: index for index, degree in enumerate(indices)}
    targets = []
    for a, b, c in indices:
        if a + b + c == cap:
            break
        targets.append((lookup[a + 1, b, c], lookup[a, b + 1, c], lookup[a, b, c + 1]))
    values = [0] * len(indices)
    values[0] = 1
    for coord_type, count in enumerate((n - sum(composition), *composition)):
        signs = tuple(1 if (coord_type & u).bit_count() % 2 == 0 else -1 for u in (1, 2, 3))
        if not count:
            continue
        for _ in range(count):
            new = values.copy()
            for i, (a, b, c) in enumerate(targets):
                value = values[i]
                if value:
                    new[a] += signs[0] * value
                    new[b] += signs[1] * value
                    new[c] += signs[2] * value
            values = new
    return values


def empty(size):
    return [0] * size


def moment_rows(weights, lines, size):
    for degree, rhs in ((0, 255), (1, 128 * N), (2, 64 * N * (N + 1))):
        yield ([w**degree for w in weights] + empty(size - len(weights)), rhs)
    for w in weights:
        row = empty(size)
        row[W_INDEX[w]] = -127
        for index, triple in enumerate(lines, len(weights)):
            row[index] = triple.count(w)
        yield (row, 0)


def ordinary_macwilliams(size):
    rows = [krawtchouk_row(N, weight) for weight in WEIGHTS]
    at_zero = krawtchouk_row(N, 0)
    for degree in range(3, N + 1):
        yield ([-row[degree] for row in rows] + empty(size - len(rows)), at_zero[degree])


def joint_rows(lines, size, cap):
    indices = compositions_upto(cap)
    lookup = {degree: index for index, degree in enumerate(indices)}
    base = joint_transform(N, (0, 0, 0), cap, indices)
    axis = [joint_transform(N, (w, 0, 0), cap, indices) for w in WEIGHTS]
    line_columns = []
    for x, y, z in lines:
        total = (x + y + z) // 2
        # The six ordered bases permute the three nonzero coordinate types.
        line_columns.append(joint_transform(N, (total - x, total - y, total - z), cap, indices))
    for i, (a, b, c) in enumerate(indices[1:], 1):
        if not a <= b <= c:
            continue
        degree = a + b + c
        six = tuple(lookup[x] for x in permutations((a, b, c)))
        three = (i, lookup[b, a, c], lookup[a, c, b])
        row = [sum(column[j] for j in three) for column in axis]
        row += [sum(column[j] for j in six) for column in line_columns]
        row += empty(size - len(row))
        nonzero_weights = tuple(degree - x for x in (a, b, c))
        if any(w in (1, 2) for w in nonzero_weights):
            yield (True, row, -base[i])
        else:
            yield (False, [-value for value in row], base[i])


def one_word_rows(lines, size, cap):
    for w in WEIGHTS:
        k_in = [krawtchouk_row(w, i) for i in range(w + 1)]
        k_out = [krawtchouk_row(N - w, i) for i in range(N - w + 1)]
        pairs = []
        for index, triple in enumerate(lines, len(WEIGHTS)):
            two_weights = []
            for a, b, c in permutations(triple):
                if a == w:
                    outside = (b + c - a) // 2
                    inside = b - outside
                    two_weights.append((k_in[inside], k_out[outside]))
            if two_weights:
                pairs.append((index, two_weights))
        for degree in range(3, cap + 1):
            for i in range(degree + 1):
                j = degree - i
                row = empty(size)
                row[W_INDEX[w]] = -(k_in[0][i] + k_in[w][i]) * k_out[0][j]
                for index, terms in pairs:
                    row[index] = -sum(a[i] * b[j] for a, b in terms)
                yield (row, 0)


def quad_rows(delta, rad, lines, size):
    n_one = 256 - delta
    one = [int(w % 4 == 2) for w in WEIGHTS]
    parity = [sum(w % 4 == 2 for w in triple) for triple in lines]
    end = len(WEIGHTS) + len(lines)
    eq = []
    for predicates, value in (
        ([int(j % 2 == 1) for j in parity], (10795 - (256 * (1 << rad) - 766) // 6) // 2),
        ([comb(j, 2) for j in parity], comb(n_one, 2)),
    ):
        eq.append((empty(len(WEIGHTS)) + predicates + empty(size - end), value))
    eq.append((one + empty(size - len(WEIGHTS)), n_one))
    eq.append((empty(end) + [1] * len(WEIGHTS), (1 << rad) - 1))
    radical_one = (1 << (rad - 1)) if delta == 128 else 0
    eq.append((empty(end) + one, radical_one))
    for i, w in enumerate(WEIGHTS):
        row = empty(size)
        row[i] = -64
        row[end + i] = 64
        for j, triple in enumerate(lines, len(WEIGHTS)):
            if parity[j - len(WEIGHTS)] % 2:
                row[j] = triple.count(w)
        eq.append((row, 0))
    return eq



def signed_joint_rows(lines, size, cap, delta):
    """Nonnegative counts of independent projected pairs of each q* type.

    In the full-rank quadratic case the unit is 1/(8*4096). The constant
    term and the negative coefficients of each count form an LP row.
    """
    assert delta in (120, 136)
    sign = 1 if delta == 136 else -1
    indices = tuple(compositions_upto(cap))
    q_index = {degree: index for index, degree in enumerate(indices)}
    base = joint_transform(N, (0, 0, 0), cap, indices)

    def dot(x, y):
        return (x & y).bit_count() % 2

    dual_actions = []
    for a, b in permutations((1, 2, 3), 2):
        action = tuple(dot(a, u) + 2 * dot(b, u) for u in (1, 2, 3))
        inverse = tuple(action.index(u) for u in (1, 2, 3))
        dual_actions.append((tuple(u - 1 for u in action), inverse))
    axis = []
    for w in WEIGHTS:
        cases = []
        for u in (1, 2, 3):
            col = joint_transform(N, tuple(w if i == u else 0 for i in (1, 2, 3)), cap, indices)
            bits = sum((1 << i) * dot(u, i + 1) * (w % 4 == 2) for i in range(3))
            cases.append((bits, col))
        axis.append(cases)
    line_columns = []
    for wx, wy, wz in lines:
        support = (wx + wy + wz) // 2
        line_columns.append(joint_transform(N, (support - wy, support - wx, support - wz), cap, indices))
    parity_lines = [tuple(w % 4 == 2 for w in triple) for triple in lines]
    kw = [krawtchouk_row(N, w) for w in (0, *WEIGHTS)]

    for b in indices[1:]:
        if tuple(sorted(b)) != b:
            continue
        d = sum(b)
        total = comb(N, b[0]) * comb(N - b[0], b[1]) * comb(N - b[0] - b[1], b[2])
        j = q_index[b]

        def parities(bits):
            return tuple(-1 if (bits & mask).bit_count() % 2 else 1 for mask in range(8))

        signed = [[base[j]] + empty(size) for _ in range(8)]
        for idx, cases in enumerate(axis, 1):
            for bits, column in cases:
                for mask, factor in enumerate(parities(bits)):
                    signed[mask][idx] += factor * column[j]

        for idx, (col, parity) in enumerate(zip(line_columns, parity_lines), len(WEIGHTS) + 1):
            for perm, back in dual_actions:
                shifted = q_index[tuple(b[i] for i in back)]
                bits = sum(1 << i for i in range(3) if parity[perm[i]])
                for mask, factor in enumerate(parities(bits)):
                    signed[mask][idx] += factor * col[shifted]

        involved = (d - b[1], d - b[0], d - b[2])
        # Marginal MacWilliams rows of the three projections.
        ordinary = []
        character = []
        for w in involved:
            multiplicity = total // comb(N, w)
            ordinary.append([row[w] * multiplicity for row in kw] + empty(size - len(WEIGHTS)))
            character.append([
                row[w] * multiplicity * (-1 if t % 4 == 2 else 1)
                for t, row in zip((0, *WEIGHTS), kw)
            ] + empty(size - len(WEIGHTS)))

        for e in product((1, -1), repeat=3):
            row = [4096 * total] + empty(size)
            for i in range(3):
                row = [x + 256 * sign * e[i] * y for x, y in zip(row, character[i])]
            for factor, mask in ((e[0] * e[1], 3), (e[0] * e[2], 6), (e[1] * e[2], 5), (e[0] * e[1] * e[2], 7)):
                row = [x + 16 * factor * y for x, y in zip(row, signed[mask])]
            # Subtract dependent projected frequencies; inclusion-exclusion
            # for u=0, v=0, u+v=0 restores 2 times the common intersection.
            for i, mask in enumerate((2, 1, 4)):
                other = [j for j in range(3) if j != i]
                if e[i] == 1 and e[other[0]] == e[other[1]]:
                    row = [
                        x - 64 * y - 4 * sign * e[other[0]] * z
                        for x, y, z in zip(row, ordinary[i], signed[mask])
                    ]
            if e == (1, 1, 1):
                row = [x + y for x, y in zip(row, signed[0])]
            yield ([-x for x in row[1:]], row[0])



def verified_dual_bound(integer_ub, integer_eq, result, objective, offset, total_variables):
    """Turn numerical LP multipliers into a rigorously checked lower bound."""
    residual = [-Fraction(x, 256) for x in objective]
    bound = Fraction(offset, 256)
    for rows, multipliers, upper in (
        (integer_ub, result.ineqlin.marginals, True),
        (integer_eq, result.eqlin.marginals, False),
    ):
        assert len(rows) == len(multipliers)
        for (row, rhs), multiplier in zip(rows, multipliers):
            y = Fraction(str(float(multiplier))).limit_denominator(100_000_000)
            if not y:
                continue
            assert not upper or y <= 0
            y /= max(1, abs(rhs), *(abs(x) for x in row))
            bound += y * rhs
            for j, coefficient in enumerate(row):
                if coefficient:
                    residual[j] += y * coefficient
    slack = max(Fraction(0), *residual)
    return bound - total_variables * slack


def solve(cap, split_cap, signed_cap):
    import numpy as np
    from scipy.optimize import linprog

    lines = tuple(line_types())
    end = len(WEIGHTS) + len(lines)
    size = end + len(WEIGHTS)
    equalities = list(moment_rows(WEIGHTS, lines, size))
    inequalities = list(ordinary_macwilliams(size))
    for equality, row, rhs in joint_rows(lines, size, cap):
        (equalities if equality else inequalities).append((row, rhs))
    inequalities.extend(one_word_rows(lines, size, split_cap))
    print(f"Line weight triples: {len(lines)}. Equalities: {len(equalities)}. Inequalities: {len(inequalities)}.")
    b3 = krawtchouk_row(N, 0)[3]
    k3 = [krawtchouk_row(N, w)[3] for w in WEIGHTS] + empty(size - len(WEIGHTS))
    inequalities.append(([-value for value in k3], b3 - 11 * 256))

    def scaled(rows):
        arrays, rhs = zip(*rows)
        aa = np.array(arrays, dtype=float)
        bb = np.array(rhs, dtype=float)
        scale = np.maximum(1, np.maximum(np.max(np.abs(aa), axis=1), np.abs(bb)))
        return aa / scale[:, None], bb / scale

    aa, bb = scaled(inequalities)
    for delta, rad in BRANCHES:
        if signed_cap and rad:
            continue
        branch_ub = inequalities
        if signed_cap:
            branch_ub = inequalities + list(signed_joint_rows(lines, size, signed_cap, delta))
        branch_eq = equalities + quad_rows(delta, rad, lines, size)
        branch_aa, branch_bb = scaled(branch_ub) if signed_cap else (aa, bb)
        aeq, beq = scaled(branch_eq)
        result = linprog(
            np.array(k3, dtype=float) / 256,
            A_ub=branch_aa,
            b_ub=branch_bb,
            A_eq=aeq,
            b_eq=beq,
            bounds=(0, None),
            method="highs",
            options={"time_limit": 120},
        )
        print((delta, rad), result.message)
        if result.success:
            print("  relaxed minimum B3", result.fun + b3 / 256)
            print("  A_w", [round(float(x), 4) for x in result.x[: len(WEIGHTS)]])
            if signed_cap and delta == 136:
                exact = verified_dual_bound(branch_ub, branch_eq, result, k3, b3, 11050)
                print("  exact lower bound exceeds 14:", exact > 14, f"(approx. {float(exact):.8f})")
    return 0


def possible_role(tau, delta, rad, distribution, lines, in_radical):
    if in_radical and (not rad or delta != 128 and tau % 2 == 0):
        return False
    odd_here = tau % 2
    if in_radical:
        odd_pairs = (delta - 2) // 2 if odd_here else 0
        mixed = 0 if odd_here else 127
    else:
        mixed = 64 if odd_here else 63
        odd_pairs = (delta - 1 - odd_here - mixed) // 2
    pair_product = 240 - 19 * tau
    if odd_pairs > pair_product:
        return False
    remaining_ones = distribution[1] - (tau == 1)
    max_one_one = min(remaining_ones // 2, odd_pairs)
    max_one_two = min(remaining_ones, distribution[2] - (tau == 2), mixed)
    expense = max(pair_product - max_one_one, 2 * (pair_product - max_one_one - max_one_two), 0)
    allowed = 13 * tau * tau - 291 * tau + 1360 + 8 * lines
    return expense <= allowed


def integral_candidates(delta, restrictions, low, high):
    rows = tuple(krawtchouk_row(N, w) for w in WEIGHTS)
    zero = krawtchouk_row(N, 0)
    coefficients = tuple(tuple(row[j] for row in rows) for j in range(4, N + 1))
    distribution = [0] * len(WEIGHTS)

    def visit(t, remaining, count, odd, pair_product, cube):
        if t > 3:
            cost = (t - 1) ** 2 // 4
            for a in range(remaining // cost + 1):
                distribution[t] = a
                yield from visit(
                    t - 1, remaining - a * cost, count + a, odd + (t % 2) * a,
                    pair_product + a * t * (t - 1), cube + a * t**3
                )
            return

        distribution[3] = remaining
        pair_product += 6 * remaining
        cube += 27 * remaining
        ones = delta - 1 - odd - remaining
        twos = (810 - pair_product) // 2
        zeros = 255 - ones - twos - remaining - count
        if min(zeros, ones, twos) < 0:
            return
        line_total, rem = divmod(6117 - ones - 8 * twos - cube, 24)
        if rem or not low <= line_total <= high:
            return
        distribution[:3] = [zeros, ones, twos]
        epsilon0 = 1 + sum(distribution[t] for t in (3, 7, 11))
        epsilon1 = sum(distribution[t] for t in (2, 6, 10))
        if epsilon0 % 2 or epsilon1 % 2:
            return
        admissible = []
        for rad in restrictions:
            # Moment matrix of the support of f times the quadratic indicator (proof §14).
            if (epsilon0 + epsilon1) % 4 != (2 if rad == 0 else 0):
                continue
            if rad == 0:
                lower = (12, 10) if delta == 120 else (10, 12)
            elif rad == 2:
                lower = (6, 6) if delta == 128 else (4, 4)
            else:
                lower = (8, 8) if delta == 96 else (8, 0)
            if epsilon0 < lower[0] or epsilon1 < lower[1] or 0 < epsilon1 < 8 and rad == 4:
                continue
            available = [0, 0]
            forced = [0, 0]
            for tau, a in enumerate(distribution):
                if not a:
                    continue
                outside = possible_role(tau, delta, rad, distribution, line_total, False)
                inside = possible_role(tau, delta, rad, distribution, line_total, True)
                if not outside and not inside:
                    break
                if inside:
                    available[tau % 2] += a
                if not outside:
                    forced[tau % 2] += a
            else:
                even_t = (1 << (rad - 1)) if delta == 128 else 0
                odd_t = (1 << rad) - 1 - even_t
                if forced[0] <= even_t <= available[0] and forced[1] <= odd_t <= available[1]:
                    admissible.append(rad)
        if not admissible:
            return
        weights = [(i, a) for i, a in enumerate(distribution) if a]
        for j, coeff in enumerate(coefficients, 4):
            total = zero[j] + sum(coeff[i] * a for i, a in weights)
            if total < 0 or total % 256:
                return
        yield (tuple(distribution), line_total, tuple(admissible))

    yield from visit(len(WEIGHTS) - 1, (delta + 476) // 4, 0, 0, 0, 0)


def scan_weights(low, high):
    import collections

    for delta in sorted({delta for delta, _ in BRANCHES}):
        ranks = [rad for d, rad in BRANCHES if d == delta]
        counts = collections.Counter()
        maximum = 0
        per_weight_minimum = [None] * len(WEIGHTS)
        for a, lines, admissible in integral_candidates(delta, ranks, low, high):
            counts[lines] += 1
            maximum = max(maximum, max(w for w, count in zip(WEIGHTS, a) if count))
            for index, count in enumerate(a):
                if count and (per_weight_minimum[index] is None or lines < per_weight_minimum[index]):
                    per_weight_minimum[index] = lines
        if counts:
            print(delta, sum(counts.values()), (min(counts), max(counts)), maximum, per_weight_minimum)
        else:
            print(delta, 0)


def verify_extremal_distributions():
    """Check the only remaining integer rows at the three extremal line counts."""
    rows_120 = list(integral_candidates(120, (0,), 11, 15))
    assert len(rows_120) == 25
    assert all(40 <= a[2] <= 45 and 7 <= a[7] <= 13 and b == 15 for a, b, _ in rows_120)

    rows_136 = list(integral_candidates(136, (0,), 11, 14))
    assert rows_136 == [((84, 107, 36, 3, 0, 15, 0, 10, 0, 0, 0, 0), 14, (0,))]
    rows_144 = list(integral_candidates(144, (2,), 11, 13))
    assert rows_144 == [((71, 140, 15, 3, 1, 0, 25, 0, 0, 0, 0, 0), 13, (2,))]

    for delta, lines, odd in ((120, 15, 27), (136, 14, 35)):
        assert (delta - 66) // 2 == odd
        assert -40 + 8 * lines == 107 - odd
    print("Extremal integer distributions: 25 (delta=120), 1 (delta=136), 1 (delta=144)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--joint-cap", type=int, default=10)
    parser.add_argument("--split-cap", type=int, default=8)
    parser.add_argument("--signed-cap", type=int, default=0)
    parser.add_argument("--integer", action="store_true")
    parser.add_argument("--extremal", action="store_true")
    parser.add_argument("--low", type=int, default=11)
    parser.add_argument("--high", type=int, default=532)
    args = parser.parse_args()
    if args.extremal:
        verify_extremal_distributions()
        raise SystemExit
    if args.integer:
        scan_weights(args.low, args.high)
    else:
        raise SystemExit(solve(args.joint_cap, args.split_cap, args.signed_cap))
