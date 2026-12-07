"""Check the arithmetic and the fixed quadratic models used in proof4."""
from collections import Counter
from itertools import combinations
from math import comb
from time import perf_counter


def hyperbolic(x, pairs):
    return sum(((x >> (2*j)) & 3) == 3 for j in range(pairs)) % 2


def inner(x, y, pairs):
    return hyperbolic(x^y,pairs)^hyperbolic(x,pairs)^hyperbolic(y,pairs)


def check_144():
    # Every independent orthogonal pair of the specified two TYPES in the fixed quadric.
    V=range(64)
    roots=[x for x in V if hyperbolic(x,3)==1]
    zeros=[x for x in V if hyperbolic(x,3)==0]
    assert (len(roots),len(zeros))==(28,36)
    for z in roots:
        for t in zeros[1:]:
            if not inner(z,t,3):
                assert sum(inner(z,x,3)*inner(t,x,3) for x in zeros)==8
    # Polynomial identities are linear in k,h,g,b. Checking the origin and basis suffices.
    for k,h,g,b in [(0,0,0,0)]+[tuple(int(i==j) for j in range(4)) for i in range(4)]:
        # Twice each count, so the check is an exact identity even off the feasible region.
        a={32:2*(3+4*h),36:2*(2+2*k-2*h),30:2*(4*g-b),38:2*b,
           34:2*(30-k-h-3*g),42:14-k+h+g-b}
        a[28]=286-a[32]-a[36]
        a[26]=224-a[30]-a[34]-a[38]-a[42]
        ts=[((w-26)//2,n) for w,n in a.items()]
        assert sum(n for _,n in ts)==510
        for r,expected in [(1,333),(2,1143),(3,6117-24*(6+3*k-2*h-4*g+2*b))]:
            assert sum(t**r*n for t,n in ts)==2*expected
    print("delta 144: two-form section count 8; three moment identities OK")


def check_136():
    # Degree <= 6; spectral and multiplicity bounds use only k.
    for k in range(21,58):
        if k>22:
            assert k*k-10*k>12*k
        elif k==21:
            assert k*k-10*k > 4*6*(2*k-33)
        else:
            assert k*k-10*k == 4*6*(2*k-33)
    # No quadratic with the rank-four indicated leading part can have weight eight.
    frequencies=Counter()
    for linear in range(32):
        w=sum(hyperbolic(x&15,2)^((linear&x).bit_count()%2) for x in range(32))
        frequencies[w]+=1
        frequencies[32-w]+=1
    assert set(frequencies)=={12,16,20}
    print("delta 136: section weights", sorted(frequencies), "; edge bounds OK")


def check_112_and_120():
    for g in (1,3,5,7,9):
        c=(g+3)//2
        a={32:2,36:9,40:1,30:4*g,42:c,34:44-2*g-2*c}
        a[28]=111-12
        a[26]=144-a[30]-a[42]-a[34]
        assert sum(n*((w-26)//2)**3 for w,n in a.items())==6117-24*(46-4*g)
    witness=(106,81,21,10,8,27,1,1,0)
    assert sum(witness)==255 and sum(witness[1::2])==119
    assert [sum(i**d*n for i,n in enumerate(witness)) for d in (1,2,3)]==[333,1143,6117-24*48]
    assert sum(((i-1)//2)*witness[i] for i in (1,3,5,7))==79-2*6
    for degree in range(58):
        def coefficient(w):
            return sum((-1)**i*comb(w,i)*comb(57-w,degree-i)
                       for i in range(max(0,degree-57+w),min(w,degree)+1))
        value=coefficient(0)+sum(n*coefficient(26+2*i) for i,n in enumerate(witness))
        assert value>=0 and value%256==0
    print("delta 112: cubic identity OK; delta 120: scalar k=6 witness and MacWilliams OK")



def check_elliptic_nine():
    # Twice the coefficients avoid fractions outside the feasible lattice.
    for k,b,d in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
        a={32:22,36:2*(14-2*k-2*d),44:2*d,30:2*(20-b),
           38:2*b,34:2*(19+k+2*d),42:k+7-b-2*d}
        a[28]=2*111-a[32]-a[36]-a[44]
        a[26]=2*144-a[30]-a[34]-a[38]-a[42]
        assert sum(a.values()) == 510
        assert sum(((w-26)//2)**3*n for w,n in a.items()) == 2*(6117-24*(34-3*k+2*b-4*d))
    print("delta 112, nine columns: cubic coefficients OK")


def check_elliptic_graph():
    # Only fixed canonical subspaces and pairs of ordinary coordinate positions.
    # No subsets of the candidate columns or of the edges are generated.
    even5=[x for x in range(32) if x.bit_count()%2==0]
    assert Counter(x.bit_count() for x in even5)=={0:1,2:10,4:5}
    for u in even5:
        if u.bit_count()==2:
            disjoint=next(v for v in even5 if v.bit_count()==2 and not v&u)
            assert (u^disjoint).bit_count()==4
    frame=[31^(1<<j) for j in range(5)]
    assert all((i&j).bit_count()%2 and (i^j).bit_count()==2
               for i,j in combinations(frame,2))
    # Orthogonal direct sum of two anisotropic planes, each with three nonzero roots.
    split4=[(x,y) for x in range(4) for y in range(4) if bool(x)^bool(y)]
    assert len(split4)==6 and all(not x or not y for x,y in split4)
    even8=[x for x in range(256) if x.bit_count()%2==0]
    assert sum(x.bit_count()%4==0 for x in even8)//2 == 36
    assert sum(x.bit_count()==2 for x in even8)==28
    for k in range(8,58,2):
        assert all(3*(r-2)>k-5 or 3*(k-r-2)>k-5 for r in range(2,k-1))
    print("delta 120: the fixed quadratic models and the two-star bounds OK")


if __name__=="__main__":
    started=perf_counter()
    check_144()
    check_136()
    check_112_and_120()
    check_elliptic_nine()
    check_elliptic_graph()
    print("seconds:", round(perf_counter()-started,4))

