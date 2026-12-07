"""Sections 26--28: the final two weights for m=13 and zero sum.
No search over the omitted coordinate, or over a collection of marks, is used.
"""
from itertools import product
from nine_zero import fibre_cost

from functools import reduce
from operator import xor
from collections import Counter
def J(x,y):return ((x&1)*(y>>1)^(x>>1)*(y&1))
def om(x):return [0,2,3,1][x]
def q(x):
 a,b,c=x&3,x>>2&3,x>>4
 return J(a,b)^J(a,c)^J(b,om(c))
def ncomp(x):return sum(bool((x>>j)&3) for j in (0,2,4))
from nine_zero import mono6
from seven_scalar import nullspace,dot,pivots
def dualQ(p):
 t=sum((-1)**(q(x)^(ncomp(x)%2)^dot(p,x)) for x in range(64))
 assert abs(t)==8
 return int(t>0)
A={x for x in range(64) if dualQ(x)}
E={x for x in range(64) if ncomp(x)<=1}

def scalar_budgets(height_square_sum):
    budgets = {}
    for n in (16, 12):
        budgets[n], remainder = divmod(4 * height_square_sum - 64*n + n*n, 16)
        assert remainder == 0
    assert budgets == {16: 27, 12: 36}
    return budgets


def translate_bound():
    assert len(A)==36 and len(E)==10 and A.isdisjoint(E)
    terms=[mono6(x) for x in range(64)]
    forms=nullspace([terms[x] for x in range(64) if x not in A|E],22)
    candidates={}
    # The unknown origin is one of the points with nominal height two.
    budgets = scalar_budgets((len(A)-1)*2**2 + len(E)*4**2)
    for n,origin in ((16,1),(12,0)):
        budget = budgets[n]
        candidates[n]=[b for b in forms if
            sum(dot(b,terms[x]) for x in A)+3*sum(dot(b,terms[x]) for x in E)-origin<=budget
            and (not origin or any(dot(b,terms[x]) for x in A))]
    total=[]
    for b,c in product(candidates[16],repeat=2):
        if b^c not in candidates[12]:
            continue
        if not any(dot(b,terms[x]) and dot(c,terms[x]) for x in A):
            continue
        nA=sum(bool(dot(b,terms[x]) or dot(c,terms[x])) for x in A)
        nE=sum(bool(dot(b,terms[x]) or dot(c,terms[x])) for x in E)
        total.append(2*(nA-1)+80-2*nE)
    print("translated model: forms",len(forms),"scalar candidates",len(candidates[16]),
          len(candidates[12]),"least feasible joint bound",min(total,default=None))
    assert not total or min(total)>90

def even_thirteen(case):
 def mask(*ii):return sum(1<<i for i in ii)
 def tri(x,y):return {x,y,x^y}
 if case==0:
  t,u=mask(3,4),mask(5,6); K=(t,u)
  omega=tri(mask(0,1),mask(0,2))|tri(t,u)
 elif case==1:
  t,u=mask(0,1),mask(6,7);K=(t,u)
  omega=tri(mask(3,4),mask(3,5))|tri(t,u)
 elif case in (2,3):
  a,b,c=3,24,96;K=(a^b,c)
  t,other=(a,b) if case==2 else (b,a)
  i=0 if case==2 else 3
  special=3 if case==2 else 0
  omega=tri(other,c)|tri(t,mask(2,7,i,special))
 else:
  K=(mask(0,2,3,4,5,7),mask(1,2,6,7))
  omega=tri(mask(3,4),mask(3,5))|tri(mask(0,3,1,6),mask(0,3,2,7))
 def enc(v):
  a,b=v&3,v>>2
  return a+((a.bit_count()%2)<<2)+((b+(b.bit_count()%2<<4))<<3)
 def outside(x):return any(dot(x,k) for k in K)
 def q(v):
  x=enc(v)
  return (x.bit_count()//2)%2 ^ int(outside(x))
 Z=set()
 for v in range(1,64):
  x=enc(v); wa=12 if outside(x) else 16-8*int(x in omega)
  d=2*x.bit_count()-wa+8-4*q(v)
  assert d%8==0
  if d==8:Z.add(v)
 assert len(Z)==13 and reduce(xor,Z)==0 and all(not q(z) for z in Z)
 H=[-6]+[sum(q(x)^q(z)^q(x^z) for z in Z)-6+2*q(x) for x in range(1,64)]
 return q,Z,H


def fixed_bounds():
    terms=[mono6(x) for x in range(64)]
    for case in range(5):
        quad,marks,height=even_thirteen(case)
        forms=nullspace([terms[x] for x in range(1,64) if height[x]==0],22)
        budgets = scalar_budgets(sum(v*v for v in height[1:]))
        candidates={n:[b for b in forms if (b&1)==((n-12)//4)%2 and
                       sum((v-1)*dot(b,terms[x]) for x,v in enumerate(height)
                           if x and v>0)<=bound] for n,bound in budgets.items()}
        totals=[]
        for b,c in product(candidates[16],repeat=2):
            d=b^c
            if d not in candidates[12]:
                continue
            cost=0
            for x,v in enumerate(height[1:],1):
                par=tuple(sorted(dot(k,terms[x]) for k in (b,c,d)))
                # fibre_cost by itself applies the m=9 secant threshold (a=v+2).
                # The following forces the additionally required zero if a=v+4 is at least 7.
                if quad(x) and v+4>=7:
                    cost+=local_secant(v,par)
                else:
                    cost+=fibre_cost(v,quad(x),par)
            totals.append(cost)
        print("weight40",case,"forms",len(forms),"joint triples",len(totals),"minimum",min(totals))
        assert min(totals)>90


def local_secant(v,par):
    from itertools import combinations_with_replacement
    best=1000
    for t in combinations_with_replacement(range(5),4):
        if sum(t)!=v or t[0] or any(26+2*v-9*i<0 for i in t):
            continue
        if tuple(sorted((t[0]+i)%2 for i in t[1:]))==par:
            best=min(best,v*v-sum(i*i for i in t))
    return best


if __name__=="__main__":
    translate_bound()
    fixed_bounds()

