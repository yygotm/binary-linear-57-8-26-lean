"""Check the scalar quadratic tests for the five-cycle in proof4, section 14."""
from collections import Counter
from itertools import combinations
from time import perf_counter

from five_derivative import null_basis, parity


def quadratic(x):
    bits = [(x >> i) & 1 for i in range(6)]
    cycle = sum(bits[i]*bits[(i+1) % 5] for i in range(5))
    return (cycle + bits[0]*bits[5] + bits[5]) % 2


def inner(x, y):
    return quadratic(x) ^ quadratic(y) ^ quadratic(x ^ y)


def row(x):
    bits = [(x >> i) & 1 for i in range(5)]
    items = [1, *bits, *(a*b for a,b in combinations(bits,2))]
    return sum(value << i for i,value in enumerate(items))


def main():
    started = perf_counter()
    unit = [1 << i for i in range(5)]
    a = [sum(inner(z,x) for z in unit) for x in range(64)]
    v = [0] + [a[x]-2+2*quadratic(x) for x in range(1,64)]
    assert sum(map(quadratic,range(64))) == 36
    assert [x for x in range(64) if a[x]%2==0] == list(range(32))
    assert Counter(v[1:]) == {0:11, 1:20, 2:15, 3:12, 4:5}
    assert all(quadratic(x)==1 for x in range(1,64) if v[x]==4)
    budget = {20:12, 16:19}
    rows = [row(x) for x in range(1,32) if v[x]==0]
    basis = null_basis(rows,16)
    assert len(basis)==5
    masks = [0]
    for t in basis:
        masks += [m ^ t for m in masks]

    counts = Counter()
    for size in (20,16):
        for coeff in masks:
            if coeff%2 != int(size==16):
                continue
            base = [0]*64
            for x in range(1,32):
                if parity(coeff & row(x)):
                    base[x] = {0:0, 2:1, 4:3}[v[x]]
            cost = sum(base)
            if cost>budget[size]:
                continue
            # The XOR of the v=3 points losing a unit of squared magnitude
            # is determined by six parities, without choosing these points.
            syndrome_bits = []
            for z in range(64):
                indices = [x for x in range(1,64) if inner(x,z)]
                numerator = sum(v[x]**2 for x in indices)
                assert numerator%4==0
                difference = numerator//4 - sum(base[x] for x in indices)
                assert difference%2==0
                syndrome_bits.append((difference//2)%2)
            solutions = [y for y in range(64)
                         if all(inner(y,z)==s for z,s in enumerate(syndrome_bits))]
            assert len(solutions)==1
            y = solutions[0]
            if y:
                assert inner(y,31)==0  # the v=3 points all have inner(x,31)=1
            free_four = sum(v[x]==4 and base[x]==0 for x in range(1,32))
            counts[size,cost,y==0,free_four] += 1
            if size==20 and cost==0:
                assert coeff==0
            if (size,cost) in ((20,0),(16,11)):
                assert y!=0
    expected = {(20,0,False,5):1, (20,12,False,3):5,
                (16,11,False,3):5, (16,15,True,3):5,
                (16,15,True,5):1, (16,19,False,1):5}
    print("size, cost, zero syndrome, free fours -> number of scalar quadratics")
    for key,n in sorted(counts.items()):
        print(key,n)
    assert counts == expected
    print("seconds:",round(perf_counter()-started,4))


if __name__ == "__main__":
    main()
