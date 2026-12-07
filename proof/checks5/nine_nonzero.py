"""Sections 17--19. Scalar inequalities for the nine-point case with nonzero sum.
The models are formulas derived in the proof. Standard-library verification only.
Pass --certify to regenerate multipliers (SciPy).
"""
from fractions import Fraction
from pathlib import Path
from itertools import combinations_with_replacement, product
from functools import lru_cache
import json
import sys

from seven_scalar import dot, lower_bound, monomials, nullspace, pivots, span
from rank36_scalar import certify

from functools import reduce
from operator import xor
def rank6_24(zeros):
 # Seven even coordinates, low six are free.
 enc=lambda x:x+((x.bit_count()%2)<<6)
 if zeros==3:
  # Pair blocks {0,1},{2,3}, singleton labels 4,5,6.
  b1,b2=3,12
  i,j,k=4,5,6
  s=(1<<i)|(1<<j)
  ome=[127^(1<<a) for a in (i,j,k)]+[s,b1|(1<<i)|(1<<k),b2|(1<<j)|(1<<k)]
 else:
  b1,b2=15,48
  s=5 # a transversal of {0,1} and {2,3}
  ome=[63,s,63^s]+[63^x for x in (3,12,48)]
 def lin(x):return (x&b1).bit_count()%2 or (x&b2).bit_count()%2
 def q(x): 
  w=enc(x)
  return (w.bit_count()//2)%2 ^ int(lin(w))
 Z=set()
 for x in range(1,64):
  w=enc(x)
  wa=12 if lin(w) else (16-8*int(w in ome))
  d=wa+2*w.bit_count()-16-4*q(x)
  assert d%8==0
  if d//8+int(w==s)==1:Z.add(x)
 return q,Z,s&63
def rank5_24(twist):
 # x,y two anisotropic planes, r in the third one; product pairing is the dual hyperbolic quadric
 def q(v):return int((v&3)!=0)^int((v>>2&3)!=0)^int((v>>4)!=0)
 Z=set()
 for v in range(1,64):
  x,y,r=v&3,v>>2&3,v>>4
  t=(int(twist and (y&1))) ^ (r>>1)
  # first three plus parity, last coordinate zero when t=0; add full length four for t=1
  wc=(2 if x else 4*t)+(2 if y else 0)
  qa=dot(x,y)^(int(twist and (y&1))) 
  wa=12 if r else 16-8*qa
  num=wa+2*wc-16-4*q(v)
  assert num%8==0
  if num//8 + int(v==16)==1:Z.add(v)
 return q,Z,16
def rank4_28():
 F=[(31^(1<<i))&15 for i in range(5)]
 other=(F[0],F[1],5,12,10)
 def q(x):return int(x&15!=0 and x&15 not in other)^int(x>>4==3)
 return q,{w^r for w in F for r in (0,16,32,48) if q(w^r)==0},48
def sing28(incidence):
 def q(x):return dot(x&3,x>>2&3)^int(x>>4!=0)
 values={(1,0),(1,1),(2,0),(2,2)}
 Y={x for x in range(1,64) if not q(x) and (x>>2&3,x>>4) in values}
 s=(1,3,37,12)[incidence]
 assert not q(s) and s not in Y
 return q,Y|{s},s


def prepare(q, marks, s, m):
    h = (m-1)//2
    def polar(x,y):
        return q(x)^q(y)^q(x^y)
    assert len(marks) == m and all(not q(z) for z in marks) and reduce(xor,marks) == s
    height = [-h]+[sum(polar(x,z) for z in marks)-h+2*q(x) for x in range(1,64)]
    parallel = span(pivots(x for x in range(1,64) if not polar(x,s)).values())
    step = next(x for x in range(1,64) if polar(x,s))
    affine = [x^step for x in parallel]
    even, odd = (affine,parallel) if h%2 else (parallel,affine)
    assert min(height[1:]) >= 0
    forms = nullspace([monomials(i) for i,x in enumerate(even) if height[x] == 0],16)
    return height, even, odd, forms


def scalar_rows(height, even, odd, b, n):
    rows = [None]*64
    for points, mask in ((even,b),(odd,(b & ~63) | (((n+2*height[0])//4)%2 if odd[0]==0 else 0))):
        for i,x in enumerate(points):
            if x:
                v = height[x]
                beta = dot(monomials(i),mask)
                rows[x] = [(4*j-2*v,j*(v-j)) for j in range(beta,v+1,2)]
    return rows[1:]


@lru_cache(None)
def required_cost(v, q, roots, parities, h):
    bounds = []
    for t in combinations_with_replacement(range(5 if q else 4),4):
        if sum(t) != v or (q and v+h-2 >= 7 and t[0]):
            continue
        if any(22+4*q+2*v-9*a < sum(x*y for x,y in zip(sorted(roots,reverse=True),
                                                            t[:i]+t[i+1:]))
               for i,a in enumerate(t)):
            continue
        if v%2 == 0 and tuple(sorted((t[0]+a)%2 for a in t[1:])) != parities:
            continue
        bounds.append(v*v-sum(a*a for a in t))
    return min(bounds,default=1000)  # exceeds every budget; means no admissible partition


def check(name, model, data, regenerate, m=9, extra=None):
    q, marks, s = model
    height, even, odd, forms = prepare(q,marks,s,m)
    cases = {}
    budget = {}
    all_high = [(x,v) for x,v in enumerate(height) if v>=4]
    profiles = {9: ((20,16,12),(16,16,16)), 11: ((18,18,10),(18,14,14)),
                13: ((16,16,12),), 15: ((14,14,14),)}[m]
    sizes_used = sorted({n for profile in profiles for n in profile})
    for n in sizes_used:
        cases[n] = {}
        numerator = 4*sum(v*v for v in height[1:])-64*n+n*n
        budget[n], remainder = divmod(numerator, 16)
        assert remainder == 0
        for b in forms:
            if even[0]==0 and (b&1) != (n+2*height[0])//4%2:
                continue
            rows = scalar_rows(height,even,odd,b,n)
            floor = sum(min(c for a,c in row) for row in rows)
            if floor > budget[n]:
                continue
            key = f"{name}/{n}/{b}"
            if regenerate:
                data[key] = certify(n,rows)
            if lower_bound(n,rows,data[key]) > budget[n]:
                continue
            restricted = [[(a,0 if height[x]>=4 else c) for a,c in row]
                          for x,row in enumerate(rows,1)]
            if regenerate:
                data[key+"/low"] = certify(n,restricted)
            lo = lower_bound(n,restricted,data[key+"/low"])
            cases[n][b] = (lo, {x:((rows[x-1][0][0]+2*v)//4)%2 for x,v in all_high})
    result = []
    for sizes in profiles:
        roots = tuple((29-m-n)//4 for n in sizes)
        costs = []
        for b,c in product(cases[sizes[0]],cases[sizes[1]]):
            if b^c not in cases[sizes[2]]:
                continue
            three = [cases[n][mask] for n,mask in zip(sizes,(b,c,b^c))]
            total = sum(lo for lo,par in three)
            for x,v in all_high:
                betas = tuple(sorted(par[x] for lo,par in three))
                total += required_cost(v,q(x),roots,betas,(m-1)//2)
            if extra is not None and total<=sum(budget[n] for n in sizes):
                total=extra(name,model,height,even,odd,(b,c,b^c),sizes,data,regenerate)
            costs.append(total)
        limit = sum(budget[n] for n in sizes)
        assert not costs or min(costs)>limit
        result.append("empty" if not costs else str(min(costs)))
    print(name, "scalar", sizes_used, tuple(len(cases[n]) for n in sizes_used),
          "least joint bounds", *result)


def main(regenerate):
    path = Path(__file__).with_name("nine_nonzero_certificates.json")
    data = {} if regenerate else json.loads(path.read_text(encoding="utf-8"))
    for name,model in (("24-r6-3",rank6_24(3)),("24-r6-1",rank6_24(1)),
                       ("24-r5-0",rank5_24(0)),("24-r5-1",rank5_24(1)),
                       ("28-n",rank4_28())):
        check(name,model,data,regenerate)
    for i in range(4):
        check(f"28-s-{i}",sing28(i),data,regenerate)
    if regenerate:
        path.write_text(json.dumps(data,sort_keys=True,separators=(",",":"))+"\n",encoding="utf-8")


if __name__ == "__main__":
    main("--certify" in sys.argv)

