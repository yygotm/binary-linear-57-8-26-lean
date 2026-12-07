"""Check the scalar Fourier certificates in Section 6. Standard library only.
Pass --certify to regenerate the rational multipliers with SciPy (optional).
"""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json
import sys


def dot(x, y):
    return (x & y).bit_count() % 2


def span(basis):
    points = [0]
    for vector in basis:
        points += [point ^ vector for point in points]
    return points


def pivots(rows):
    basis = {}
    for row in rows:
        for j in sorted(basis, reverse=True):
            if row >> j & 1:
                row ^= basis[j]
        if row:
            basis[row.bit_length() - 1] = row
    return basis


def nullspace(rows, variables):
    basis = pivots(rows)
    free = []
    for j in range(variables):
        if j not in basis:
            vector = 1 << j
            for k in sorted(basis):
                if dot(vector, basis[k]):
                    vector ^= 1 << k
            free.append(vector)
    return span(free)


def monomials(x):
    bits = [(x >> i) & 1 for i in range(5)]
    terms = [1] + bits + [a * b for a, b in combinations(bits, 2)]
    return sum(t << i for i, t in enumerate(terms))


def model(length):
    if length == 5:
        def q(x):
            u = x & 15
            a = u + ((u.bit_count() % 2) << 4)
            return (a.bit_count() // 2 + ((x >> 4) & 1) * (x >> 5)) % 2

        marks = [((31 ^ (1 << i)) & 15) + ((i < 2) << 4)
                 + ((2 <= i < 4) << 5) for i in range(5)] + [16, 32]
    else:
        pairs = ((0, 1), (3, 4), (2, 3), (2, 4), (0, 5), (1, 5), (1, 3))

        def q(x):
            return sum((x >> i & 1) * (x >> j & 1) for i, j in pairs) % 2

        marks = [1, 5, 2, 6, 8, 40, 16]
    assert sum(q(y) == 0 for y in range(64)) == 28
    assert len(pivots(marks)) == 6 and all(q(z) == 0 for z in marks)
    height = [0] + [sum(q(x ^ z) ^ q(x) ^ q(z) for z in marks) - 3 + 2*q(x)
                    for x in range(1, 64)]
    even = [x for x in range(1, 64) if height[x] % 2 == 0]
    origin = even[0]
    parallel = span(pivots(x ^ origin for x in even).values())
    even = [origin ^ x for x in parallel]
    assert len(parallel) == 32 and not set(even).intersection(parallel)
    quadratics = nullspace([monomials(i) for i,x in enumerate(even) if height[x] == 0], 16)
    return height, parallel, even, quadratics


def choices(n, b, parallel, height):
    beta_zero = ((n - 6) // 4) % 2
    rows = []
    for i, x in enumerate(parallel[1:], 1):
        beta = beta_zero ^ dot(b, monomials(i) & ~63)
        v = height[x]
        rows.append([(4*j - 2*v, j*(v-j)) for j in range(beta, v+1, 2)])
    return rows


def generate(n, rows):
    # Slacks make the auxiliary LP feasible. Their cost does not apply to an actual code.
    import numpy as np
    from scipy.optimize import linprog
    table = [(i, a, loss) for i,row in enumerate(rows,1) for a,loss in row]
    eq = [[i == j for i,a,loss in table] for j in range(1,32)]
    matrix = []
    limits = []
    for k in range(32):
        row = [(-1)**dot(k,i)*a for i,a,loss in table]
        matrix.extend([row, [-t for t in row]])
        limits.extend([64-n,n])
    ub = np.column_stack((matrix, -np.eye(64)))
    eq = np.column_stack((eq, np.zeros((31,64))))
    result = linprog([loss for i,a,loss in table] + [20]*64,
                     A_ub=ub, b_ub=limits, A_eq=eq, b_eq=[1]*31, method="highs")
    assert result.success
    slopes = result.ineqlin.marginals
    answer = {}
    for k in range(32):
        rat = Fraction(float(slopes[2*k+1] - slopes[2*k])).limit_denominator(1000)
        if rat:
            answer[str(k)] = str(rat)
    return answer


def lower_bound(n, rows, certificate):
    # For any feasible Fourier value X in [0,64], h*X <= 64*max(h,0).
    slopes = [(int(k), Fraction(val)) for k,val in certificate.items()]
    total = sum(n*h - 64*max(h,0) for k,h in slopes)
    for i,row in enumerate(rows,1):
        coefficient = sum((-1)**dot(k,i)*h for k,h in slopes)
        total += min(loss + coefficient*a for a,loss in row)
    return total


def check(regenerate):
    path = Path(__file__).with_name("scalar_certificates.json")
    data = {} if regenerate else json.loads(path.read_text(encoding="utf-8"))
    for length in (4,5):
        height, parallel, even, quadratics = model(length)
        table = {}
        budgets = {}
        for n in (14,18,22):
            numerator = 4*sum(v*v for v in height) - 64*n + n*n
            assert numerator % 16 == 0
            budgets[n] = numerator // 16
            table[n] = {}
            for b in quadratics:
                base = sum((1 if height[x] == 2 else 3)*dot(monomials(i),b)
                           for i,x in enumerate(even))
                if base > budgets[n]:
                    continue
                rows = choices(n,b,parallel,height)
                key = f"{length}/{n}/{b}"
                if regenerate:
                    data[key] = generate(n,rows)
                bound = base + lower_bound(n,rows,data[key])
                if bound <= budgets[n]:
                    table[n][b] = bound
        print(f"length={length}, quadratics={len(quadratics)}, "
              f"scalar survivors (14,18,22)={tuple(map(len,table.values()))}")
        assert not table[22]
        high = [monomials(i) for i,x in enumerate(even) if height[x] == 4]
        costs = []
        for b, d in product(table[18], repeat=2):
            if b ^ d in table[14]:
                extra = 8*sum(dot(h,b) == dot(h,d) == 0 for h in high)
                costs.append(table[18][b]+table[18][d]+table[14][b^d]+extra)
        limit = 2*budgets[18]+budgets[14]
        assert min(costs) > limit
        print(f"pairs={len(costs)}, lower bound={min(costs)}, available={limit}")
    if regenerate:
        path.write_text(json.dumps(data, sort_keys=True, separators=(",",":"))+"\n",encoding="utf-8")


if __name__ == "__main__":
    check("--certify" in sys.argv)

