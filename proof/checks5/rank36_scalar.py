"""Section 15: compare the scalar Parseval budget with the cost at the large fibre.
Standard-library verification. Optional --certify regenerates the rational bounds.
"""
from fractions import Fraction
from pathlib import Path
import json
import sys

from seven_scalar import dot, lower_bound, monomials, nullspace, pivots, span


def q(x):
    """An elliptic four-space on the low bits, orthogonally summed with a hyperbolic pair."""
    u = (x & 15).bit_count()
    return ((u + u % 2) // 2 + (x >> 4 & 1) * (x >> 5)) % 2


def polar(x, y):
    return q(x) ^ q(y) ^ q(x ^ y)


def scenario(m):
    v = 1
    s = next(x for x in range(1, 64) if not q(x) and polar(v, x) == (m == 11))
    marks = {z for z in range(1, 64) if not q(z) and polar(v, z)} ^ {s}
    assert len(marks) == m
    h = (m - 1) // 2
    height = [-h] + [sum(polar(x, z) for z in marks) - h + 2 * q(x)
                     for x in range(1, 64)]
    assert height[v] == 8
    parallel = span(pivots(x for x in range(1, 64) if not polar(s, x)).values())
    step = next(x for x in range(1, 64) if polar(s, x))
    affine = [step ^ x for x in parallel]
    even, odd = (affine, parallel) if h % 2 else (parallel, affine)
    quadratics = nullspace([monomials(i) for i, x in enumerate(even) if height[x] == 0], 16)
    return height, even, odd, quadratics


def constraints(height, even, odd, b, n):
    j0 = (n + 2 * height[0]) // 4
    if 0 in even and (b & 1) != j0 % 2:
        return None
    odd_form = (b & ~63) | (j0 % 2 if 0 in odd else 0)
    rows = [None] * 64
    for half, form in ((even, b), (odd, odd_form)):
        for i, x in enumerate(half):
            if x == 0:
                continue
            bit = dot(form, monomials(i))
            v = height[x]
            # Some root direction must split the fibre of sum eight into 3+5 or 4+4.
            js = [j for j in range(bit, v + 1, 2) if x != 1 or min(j, 8-j) >= 3]
            if not js:
                return None
            rows[x] = [(4*j - 2*v, j*(v-j)) for j in js]
    return rows[1:]


def certify(n, rows):
    import numpy as np
    from scipy.optimize import linprog
    terms = [(x, a, loss) for x, row in enumerate(rows, 1) for a, loss in row]
    matrix = np.array([[(-1)**dot(p, x)*a for x, a, loss in terms] for p in range(64)])
    constraints = np.vstack((matrix, -matrix))
    # Artificial slacks only help construct multipliers. Verification uses the original bounds.
    constraints = np.column_stack((constraints, -np.eye(128)))
    equalities = np.array([[i == x for x, a, loss in terms] for i in range(1, 64)])
    equalities = np.column_stack((equalities, np.zeros((63, 128))))
    sol = linprog([loss for x, a, loss in terms] + [20]*128, A_ub=constraints,
                  b_ub=[64-n]*64+[n]*64, A_eq=equalities, b_eq=[1]*63, method="highs")
    assert sol.success
    slopes = sol.ineqlin.marginals
    result = {}
    for p in range(64):
        h = Fraction(float(slopes[64+p]-slopes[p])).limit_denominator(1000)
        if h:
            result[str(p)] = str(h)
    return result


def main(regenerate):
    path = Path(__file__).with_name("rank36_certificates.json")
    data = {} if regenerate else json.loads(path.read_text(encoding="utf-8"))
    for m, sizes in ((11, (10, 14, 18)), (13, (12, 16))):
        height, even, odd, quadratics = scenario(m)
        for n in sizes:
            budget, rem = divmod(4*sum(v*v for v in height[1:])-64*n+n*n, 16)
            assert not rem
            bounds = []
            for b in quadratics:
                rows = constraints(height, even, odd, b, n)
                if rows is None:
                    continue
                key = f"{m}/{n}/{b}"
                bound = sum(min(cost for a, cost in row) for row in rows)
                if bound <= budget:
                    if regenerate:
                        data[key] = certify(n, rows)
                    bound = lower_bound(n, rows, data[key])
                assert bound > budget
                bounds.append(bound)
            print(f"m={m}, n={n}, scalar cases={len(bounds)}, "
                  f"least certified bound={min(bounds)}, budget={budget}")
    if regenerate:
        path.write_text(json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n",
                        encoding="utf-8")


if __name__ == "__main__":
    main("--certify" in sys.argv)

