"""Local root-height histograms and exact dual inequalities (Section 24).
SciPy is used only to find multipliers. Every inequality is checked with integers.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
from seven_scalar import dot
from nine_nonzero import scalar_rows

DEN = 1 << 23


def local_types(v, q, h, roots, high, forced, other_singular):
    types=set()
    for t in combinations_with_replacement(range(5 if q else 4),4):
        if sum(t)!=v or (forced and 4 not in t) or (not high and 4 in t):
            continue
        if q and v+h-2>=7 and t[0]:
            continue
        if any(22+4*q+2*v-9*a < sum(x*y for x,y in zip(sorted(roots,reverse=True),
                                                         t[:i]+t[i+1:]))
               for i,a in enumerate(t)):
            continue
        ks=[min(t[0]+a,v-t[0]-a) for a in t[1:]]
        score=sum((2*j+1-q)**3+3*other_singular*(2*j+1-q)*(2*j-q) for j in t)
        types.add((tuple(ks.count(k) for k in range(v//2+1)),score))
    return sorted(types)


def values(n,a,degree):
    return a if degree==1 else (a*a-n)//2


def limits(n,p,degree):
    if degree==1:
        return n,64
    return comb(n,2),0 if p==0 else 64*(n//2)


def dual(ns, height, rows, types, score_limit, degree):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    objective=[]; bounds=[]; ri=[]; ci=[]; vals=[]; rhs=[]
    def var(cost,lo=None,hi=None):
        index=len(objective); objective.append(cost); bounds.append((lo,hi))
        return index
    def le(terms,b):
        index=len(rhs); rhs.append(b)
        for i,a in terms:
            if a:
                ri.append(index); ci.append(i); vals.append(a)
    multipliers={}
    for i,n in enumerate(ns):
        for d in range(1,degree+1):
            for p in range(64):
                origin,upper=limits(n,p,d)
                plus=var(upper-origin,0,20)
                minus=var(origin,0,20)
                multipliers[i,d,p]=plus,minus
    lam=var(score_limit,0,10); prices={}
    for x,v in enumerate(height[1:],1):
        prices[x]=[var(0,0,0) if k==0 else var(0,-100,100) for k in range(v//2+1)]
        top=var(1)
        for hist,score in types[x]:
            le([(prices[x][k],c) for k,c in enumerate(hist)]+[(top,-1),(lam,-score)],0)
        for i,n in enumerate(ns):
            low=var(-1)
            for a,loss in rows[i][x-1]:
                j=(a+2*v)//4; k=min(j,v-j)
                terms=[(low,1),(prices[x][k],-1)]
                for d in range(1,degree+1):
                    val=values(n,a,d)
                    if val:
                        for p in range(64):
                            term=val*(-1)**dot(p,x)
                            plus,minus=multipliers[i,d,p]
                            terms.extend(((plus,-term),(minus,term)))
                le(terms,loss)
    mat=coo_matrix((vals,(ri,ci)),shape=(len(rhs),len(bounds))).tocsr()
    sol=linprog(objective,A_ub=mat,b_ub=rhs,bounds=bounds,method='highs')
    assert sol.success,sol.message
    h=[]
    for (i,d,p),(plus,minus) in multipliers.items():
        value=round(DEN*(sol.x[plus]-sol.x[minus]))
        if value:
            h.append([i,d,p,value])
    pi=[[x,k,a] for x,group in prices.items() for k,ind in enumerate(group)
        if (a:=round(DEN*sol.x[ind]))]
    return (round(DEN*sol.x[lam]),h,pi)


def verify(ns,height,rows,types,score_limit,certificate):
    lam,terms,prices=certificate
    assert lam>=0
    result=-lam*score_limit
    h={}
    for i,d,p,a in terms:
        assert d in (1,2) and i in range(3) and p in range(64)
        origin,upper=limits(ns[i],p,d)
        result+=origin*a-upper*max(a,0)
        h.setdefault((i,d),[]).append((p,a))
    pi={(x,k):a for x,k,a in prices}
    for x,v in enumerate(height[1:],1):
        result-=max(sum(c*pi.get((x,k),0) for k,c in enumerate(hist))-lam*score
                    for hist,score in types[x])
        for i,n in enumerate(ns):
            rates={d:sum(a*(-1)**dot(p,x) for p,a in h.get((i,d),())) for d in (1,2)}
            op=[]
            for a,cost in rows[i][x-1]:
                j=(a+2*v)//4; k=min(j,v-j)
                op.append(cost*DEN+pi.get((x,k),0)+sum(rates[d]*values(n,a,d) for d in rates))
            result+=min(op)
    return Fraction(result,DEN)


_cache={}


def extra(name,model,height,even,odd,polynomials,sizes,data,regenerate):
    # Root groups of equal size can be permuted together with their scalar forms.
    m=len(model[1]); h=(m-1)//2
    roots=tuple((29-m-n)//4 for n in sizes)
    root_cube=sum((2*r+1)**3 for r in roots)
    budget=sum((4*sum(v*v for v in height[1:])-64*n+n*n)//16 for n in sizes)
    assert tuple(sizes) in ((14,14,14),(16,16,12))
    polynomials=(tuple(sorted(polynomials)) if m==15 else tuple(sorted(polynomials[:2]))+polynomials[2:])
    key=name+'/'+'/'.join(map(str,polynomials))
    if key in _cache:
        return _cache[key]
    q,marks,s=model
    rows=[scalar_rows(height,even,odd,b,n) for b,n in zip(polynomials,sizes)]
    alternatives=[0]+[x for x,v in enumerate(height) if x and q(x) and v>=5]
    bounds=[]
    for e in alternatives:
        types={x:local_types(v,q(x),h,roots,bool(e),x==e,int(bool(e) and not q(x^e)))
               for x,v in enumerate(height) if x}
        if not all(types.values()):
            continue
        limit=(5877-48*(height[e]-5) if e else 6117-24*11)-root_cube
        tag=key+'/pair/'+str(e)
        if regenerate:
            first=dual(sizes,height,rows,types,limit,1)
            if verify(sizes,height,rows,types,limit,first)>budget:
                data[tag]=first
            else:
                data[tag]=dual(sizes,height,rows,types,limit,2)
        bound=verify(sizes,height,rows,types,limit,data[tag])
        assert bound>budget,(name,polynomials,e,bound)
        bounds.append(bound)
    assert bounds
    _cache[key]=min(bounds)
    return _cache[key]

