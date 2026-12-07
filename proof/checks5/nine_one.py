"""Exact integer checks for Section 12, including the split MacWilliams test.
All dynamic-programming states are counts or moments, never placements of columns.
"""
from math import comb
from itertools import combinations_with_replacement, product
from functools import lru_cache
def dot(x,y):return (x&y).bit_count()%2
def qa(w):return int((w&3)!=0)^int((w&12)!=0)
def B(x,y):return qa(x)^qa(y)^qa(x^y)
def lin(i,w):return dot(i,16+w)
O=[w for w in range(16) if qa(w)]
@lru_cache(None)
def options(q,v,weights,mag,parity):
    out=set()
    for delta in mag:
        if (v-delta)<0 or (v-delta)%2:continue
        vp,vm=(v+delta)//2,(v-delta)//2
        for a in cwr4(q,v,vp):
          for b in cwr4(q,v,vm):
            if parity==0 and (sum(x%2 for x in a)+sum(x%2 for x in b))%4:continue
            hs=a+b
            o=sum(t%2 for t in hs)
            if o not in weights:continue
            out.add((o*(1-q),o*q,hs.count(3)*q,hs.count(3)*(1-q),hs.count(4),sum(x*x for x in hs),int(delta==4)))
    return tuple(out)
@lru_cache(None)
def cwr4(q,total,half):
    cap=(20+4*q+2*half-total)//8
    return [hs for hs in combinations_with_replacement(range(cap+1),4) if sum(hs)==half]
@lru_cache(None)
def hist_states(types):
    ret={(0,0,0,0,0,0,0)}
    for q,v,fs,mag,parity in types:
        ret={tuple(x+y for x,y in zip(a,b)) for a in ret for b in options(q,v,fs,mag,parity)}
    return ret
def alltypes(edges):
    w1,w2=[O[i]^O[j] for i,j in edges]
    q=[1^qa(w) for w in range(16)]
    v=[4*q[w]+2*sum(B(w,t)^qa(t) for t in (w1,w2)) for w in range(16)]
    low=[w for w in range(16) if v[w]<4]
    linear=[i for i in range(32) if all(not lin(i,w) for w in low)]
    quad=[i for i in range(32) if all(not (lin(i,w)^qa(w)) for w in low)]
    types=set()
    def add(fs,beta_lambda,rank):
        for doubles in (1,2):
            
            # relax positions of the exceptional magnitude four using pointwise bounds only
            mags=[(2,) if ((v[w]//2+beta_lambda)%2) else ((0,4) if doubles==1 else (0,)) for w in range(16)]
            if any(v[w]<min(mags[w]) for w in range(16)):continue
            period = rank == 2 and beta_lambda == 0 and all(allowed == (2,6) for allowed in fs)
            types.add((period, doubles, tuple(sorted((q[w],v[w],fs[w],mags[w],rank) for w in range(16)))))
    for i,j,k in product(linear,linear,quad):
        add([(4,) if (lin(i,w)|lin(j,w)|(qa(w)^lin(k,w))) else (0,8) for w in range(16)],0,0)
    if min(v)>0:
        for isz,k in product(range(2),range(32)):
            d=[(qa(w)*isz)^lin(k,w) for w in range(16)]
            if any(d[w] and v[w]<4 for w in low):continue
            add([(4,) if t else (2,6) for t in d],isz,2)
    return types
def check(edges):
    types=alltypes(edges)
    res=set()
    before=set()
    for period, doubles, tt in types:
      for o0,o1,b,d,eout,sq,peaks in hist_states(tt):
        if period and 1+3+4+o0+o1>32:continue
        if peaks != (2 if doubles == 1 else 0):continue
        # nondistinguished H: even, sum T sing 16 and nons 16
        for ein in range(5):
            if eout:continue
            e=eout+ein
            if sq+7+64+8*ein !=223:continue # 258-35=223
            h,g=3+o0,4+o1
            if (39-4-h-2*d)%2:continue
            A=[0]*9; A[3]=h-d;A[5]=(35-h-2*d)//2; A[7]=d;A[1]=111-sum(A)
            A[2]=g-b;A[6]=b;A[8]=e
            if (76-g-2*b-4*e)%2:continue
            A[4]=(76-g-2*b-4*e)//2;A[0]=144-A[2]-b-e-A[4]
            B3,rem=divmod(6117-sum(a*i**3 for i,a in enumerate(A)),24)
            if min(A)<0 or rem or B3<11 or e and B3<25:continue
            before.add(tuple(A))
            if not ein or test42(tuple(A),ein,B3):res.add(tuple(A))
    print(f"edges={edges}, aggregate types={len(types)}, spectra={len(before)}, "
          f"weight-42 counts={sorted({row[8] for row in before})}, compatible pair tables={len(res)}")
    assert before and not res
def pair_rows(counts,both,cubebound):
    sol=[]
    def visit(i,J,cost,used1,usedOdd,chosen):
        if i==1:
            n11=both-usedOdd;n01=counts[1]-used1-2*n11
            n00tw=counts[0]-(sum(counts[2:])-sum(chosen))-n01
            if min(n11,n01,n00tw)<0 or n00tw%2:return
            rows={(0,0):n00tw//2,(0,1):n01,(1,1):n11}
            for t,x in zip(range(8,1,-1),chosen):
                rows[(1,t)]=x;rows[(0,t)]=counts[t]-x
            sol.append((J,cost,tuple((a,b,n) for (a,b),n in rows.items() if n)))
            return
        upper=min(counts[i],(32-J)//(i//2),(cubebound-cost)//(i*(i-1)))
        if i%2:upper=min(upper,both-usedOdd)
        for x in range(upper+1):
            visit(i-1,J+(i//2)*x,cost+i*(i-1)*x,used1+x,usedOdd+i%2*x,chosen+(x,))
    visit(8,0,0,0,0,())
    return sol
@lru_cache(None)
def kr(n,w,d):
    return sum((-1)**j*comb(w,j)*comb(n-w,d-j) for j in range(max(0,d+w-n),min(d,w)+1))
@lru_cache(None)
def moments(h,rows):
    # c outside zeros: 15 coords, z not in support of c. First block 42, second 14.
    result=[]
    for s,t,ez in CHECKS:
        value=0
        for a,b,n in rows:
            k=5+a+b
            inside=26+2*a-k
            outside=k-(1-h)
            value+=n*(kr(42,inside,s)+kr(42,42-inside,s))*kr(14,outside,t)*(-1)**((1-h)*ez)
        result.append(value)
    return tuple(result)
CHECKS=[(s,t,ez) for s in range(0,7,2) for t in range(min(14,6-s)+1) for ez in (0,1)]
@lru_cache(None)
def test42(A,ein,B3):
    assert ein
    H=[52+ein,52,4,3,8-2*ein,8,0,0,ein]
    X=[x-h for x,h in zip(A,H)]
    if min(X)<0:return False
    H[8]-=1
    limit=8*B3-136
    inside=pair_rows(H,16,limit)
    outside=pair_rows(X,8,limit)
    initial=[2*comb(42,s)*comb(14,t) for s,t,z in CHECKS]
    for J,u,L in inside:
        
        for K,v,R in outside:
            if J+K!=32 or u+v>limit or (limit-u-v)%32:continue
            if all((a+b+c)%256==0 and a+b+c>=0 for a,b,c in zip(initial,moments(1,L),moments(0,R))):
                return True
    return False
for ed in [[(0,1),(0,2)],[(0,1),(2,3)]]:check(ed)

