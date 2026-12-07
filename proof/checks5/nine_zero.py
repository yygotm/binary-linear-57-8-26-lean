"""Section 16: four analytically determined models and scalar quadratic differences."""
from collections import Counter
from functools import reduce
from operator import xor
from itertools import combinations
from seven_scalar import dot, nullspace
from itertools import combinations_with_replacement, product
from functools import lru_cache
def hyper(x):return int(x==3)
def an(x):return int(x!=0)
def J(x,y):return dot(x,((y&1)<<1)|(y>>1))
def model9(shape):
 if shape in ('0333','1233'):
  def q(x):return J(x&3,x>>2&3)^an(x>>4)
  g=0 if shape=='0333' else 1
  marks=[1,2,3]
  for j in (1,2,3):
   e=j if j==g else 0
   a={1:2,2:3,3:1}[j]^e
   marks.extend([a^(j<<2)^(j<<4),e^(j<<2)])
 elif shape=='1224':
  def q(x):return hyper(x&3)^an(x>>2&3)^hyper(x>>4)
  marks=[1,16,17,32,33]
  for w in range(4):
   L=3*(w%2)
   marks.append((an(w)^hyper(L)) ^ 2 ^ (w<<2) ^ (L<<4))
 elif shape=='2223':
  def q(x):return an(x&3)^an(x>>2&3)^an(x>>4)
  marks=[a^(d<<2) for a in (2,3) for d in (1,2,3)]
  marks += [w^(j<<4) for j,w in [(1,2),(2,2),(3,1)]]
 assert len(set(marks))==9 and reduce(xor,marks)==0 and all(not q(z) for z in marks)
 return q,marks
def mono6(x):
 bits=[x>>i&1 for i in range(6)]
 return sum(a<<i for i,a in enumerate([1]+bits+[a*b for a,b in combinations(bits,2)]))
def data9(shape):
 q,Z=model9(shape)
 H=[-4]+[sum(q(x)^q(x^z)^q(z) for z in Z)-4+2*q(x) for x in range(1,64)]
 return H,q,Z

@lru_cache(None)
def fibre_cost(v, q, parities):
    minimum = 1000
    for t in combinations_with_replacement(range(5 if q else 4), 4):
        if sum(t) != v or any(22+4*q+2*v-9*i < 0 for i in t):
            continue
        if q and v+4-2*q >= 7 and t[0]:
            continue
        if tuple(sorted((t[0]+j) % 2 for j in t[1:])) != parities:
            continue
        minimum = min(minimum, v*v - sum(j*j for j in t))
    return minimum


def check(shape):
    height, q, marks = data9(shape)
    terms = [mono6(x) for x in range(64)]
    forms = nullspace([terms[x] for x in range(1,64) if height[x] == 0], 22)
    for sizes in ((20,16,12), (16,16,16)):
        candidates = []
        budgets = []
        for n in sizes:
            budget = (4*sum(v*v for v in height[1:])-64*n+n*n)//16
            budgets.append(budget)
            candidates.append([b for b in forms if (b&1) == ((n-8)//4)%2 and
                               sum((v-1)*dot(b,terms[x]) for x,v in enumerate(height)
                                   if x and v > 0) <= budget])
        survivors = []
        for b,c in product(*candidates[:2]):
            d = b ^ c
            if d not in candidates[2]:
                continue
            cost = sum(fibre_cost(v,q(x),tuple(sorted(dot(k,terms[x]) for k in (b,c,d))))
                       for x,v in enumerate(height) if x and v)
            if cost <= sum(budgets):
                survivors.append((b,c,d,cost))
        print(shape, sizes, "individual", [len(a) for a in candidates], "survivors", survivors)
        if sizes[0] == 20:
            assert not survivors
        else:
            expected = 72 if shape in ('0333','1233') else 64
            assert survivors == [(0,0,0,expected)]
            assert Counter(height[1:])[4] == (9 if expected == 72 else 6)


if __name__ == "__main__":
    for shape in ('0333','1233','1224','2223'):
        check(shape)

