"""One scalar quadratic root derivative on a fixed six-dimensional space."""
from collections import Counter
from itertools import combinations
from time import perf_counter


def parity(x):
    return x.bit_count() % 2


def quadratic(x):
    bits = [(x >> i) & 1 for i in range(6)]
    a,b,c,d,e,f = bits
    return (a*b + c*d + e*f + e + f) % 2


def inner(x,y):
    return quadratic(x) ^ quadratic(y) ^ quadratic(x^y)


def monomials(x):
    values = [(x >> i) & 1 for i in range(6)]
    entries = [1, *values, *(values[i]*values[j] for i,j in combinations(range(6),2))]
    return sum(value << i for i,value in enumerate(entries))


def null_basis(rows, n):
    pivots = {}
    for row in rows:
        for i in sorted(pivots, reverse=True):
            if row & (1 << i):
                row ^= pivots[i]
        if row:
            pivots[row.bit_length()-1] = row
    basis = []
    for i in range(n):
        if i in pivots:
            continue
        vector = 1 << i
        for pivot in sorted(pivots):
            if parity(vector & pivots[pivot]):
                vector ^= 1 << pivot
        basis.append(vector)
    return basis


def main():
    start = perf_counter()
    fixed_points = (1,2,4,8,15)
    budget = {x:sum(inner(x,y) for y in fixed_points)-2+2*quadratic(x)
              for x in range(1,64)}
    assert Counter(budget.values()) == {0:17, 2:39, 4:7}
    zero_rows = [monomials(x) for x,v in budget.items() if v == 0]
    basis = null_basis(zero_rows,22)
    assert len(basis) == 5
    kernels = [0]
    for direction in basis:
        kernels += [direction ^ row for row in kernels]
    small_zero = []
    small_one = []
    for coeff in kernels:
        assert not any(parity(coeff & row) for row in zero_rows)
        costs = Counter(budget[x] for x in budget if parity(coeff & monomials(x)))
        cost = costs[2]+3*costs[4]
        if not (coeff & 1) and cost <= 12:
            small_zero.append(coeff)
        if coeff & 1 and cost <= 19:
            small_one.append((costs[2],costs[4]))
    assert small_zero == [0]
    assert Counter(small_one) == {(15,0):6}
    print("budget histogram", sorted(Counter(budget.values()).items()))
    print("quadratic nullity", len(basis), "scalar functions", len(kernels))
    print("zero constant, cost <= 12:", len(small_zero), "(identically zero)")
    print("one constant, cost <= 19:", dict(Counter(small_one)))
    print("seconds:", round(perf_counter()-start,4))


if __name__ == "__main__":
    main()

