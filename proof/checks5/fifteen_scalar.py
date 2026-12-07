"""Exact Section 8 bounds for the fifteen points; --certify is optional."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import sys

from seven_scalar import dot, generate, lower_bound, monomials, nullspace, pivots, span


def run(regenerate):
    def q4(x):
        # Four free bits of the even-weight space of length five.
        return ((x.bit_count() + x.bit_count()%2)//2) % 2

    def q(x):
        return q4(x & 15) ^ ((x >> 4 & 1) * (x >> 5))

    marks = [32 + w + 16*q4(w) for w in range(1,16)]
    height = [0] + [sum(q(x ^ z) ^ q(x) ^ q(z) for z in marks) - 7 + 2*q(x)
                    for x in range(1,64)]
    even = [x for x in range(1,64) if height[x]%2 == 0]
    origin = even[0]
    parallel = span(pivots(x ^ origin for x in even).values())
    even = [x ^ origin for x in parallel]
    quadratics = nullspace([monomials(i) for i,x in enumerate(even) if height[x] == 0],16)
    assert sorted(height[1:]) == [0]*11+[1]*15+[2]*20+[3]*16+[8]
    assert len(quadratics) == 32
    n = 14
    budget = (4*sum(v*v for v in height) - 64*n + n*n)//16
    assert budget == 32
    path = Path(__file__).with_name("fifteen_certificates.json")
    data = {} if regenerate else json.loads(path.read_text(encoding="utf-8"))
    bounds = {}
    for b in quadratics:
        base = sum(dot(monomials(i),b) for i,x in enumerate(even) if height[x] == 2)
        rows = []
        for i,x in enumerate(parallel[1:],1):
            beta = dot(b,monomials(i) & ~63)  # v_0=-7, n=14, hence j_0=0
            v = height[x]
            rows.append([(4*j-2*v,j*(v-j)) for j in range(beta,v+1,2)])
        if regenerate:
            data[str(b)] = generate(n,rows)
        bounds[b] = base + lower_bound(n,rows,data[str(b)])
    # At the one fibre with sum eight, at most one entry can be four:
    # two weight-44 words at root distance 28 cannot fit in length 57.
    # Thus the sum of their squares is at most 4^2+3^2+1^2=26.
    minimum = min(bounds[b]+bounds[c]+bounds[b^c]+38 for b,c in product(bounds,repeat=2))
    print(f"quadratics={len(quadratics)}, scalar minimum={min(bounds.values())}, "
          f"joint minimum with uniform extra 38={minimum}, available={3*budget}")
    assert minimum > 3*budget
    if regenerate:
        path.write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n",encoding="utf-8")


if __name__ == "__main__":
    run("--certify" in sys.argv)

