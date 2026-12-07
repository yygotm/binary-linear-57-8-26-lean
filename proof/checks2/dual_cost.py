"""Dual lower bound: charge violated cubic interpolation checks to the point penalties."""
from functools import lru_cache
from itertools import combinations
from weight48 import profiles
from weight46 import MISSING, all_forms, chart, forms


@lru_cache(None)
def cubic_row(x):
    return sum(1<<m for m in range(128) if m.bit_count()<=3 and x&m==m)


def solve(n,mask,weights):
    def Q(z):
        return (mask>>z)&1
    def B(i,j):
        return Q(i)^Q(j)^Q(i^j)^Q(0)
    units = [1<<i for i in range(6)]
    terms = [a|b|c|d for a,b,c,d in combinations(units,4)
             if B(a,b)*B(c,d)^B(a,c)*B(b,d)^B(a,d)*B(b,c)]
    cap = 31 if n==48 else 50
    paid = 0
    penalty = {}
    rhs = {}
    for x,b in enumerate(weights):
        y,z = divmod(x,64)
        if x:
            s = b-(52-n)//2
            bit = Q(z) ^ (int(n==46 and y==0)*Q(0))
            pair = [(u*(s-u),u//2%2) for u in range(1-bit,s+1,2)]
            if not pair:
                return False
            lo,k = min(pair)
            paid += lo
            alt = min((p for p,j in pair if j!=k),default=10000)
            diff = alt-lo
        else:
            k,diff = 1,10000
        if diff:
            penalty[x] = diff
            rhs[x] = k ^ (sum(x&m==m for m in terms)%2)
    # Each conflicting subset forces at least one expensive value. Subtract
    # the charge from all its members, so reusing a point never overcharges.
    while paid<=cap:
        basis = {}
        for x in sorted(penalty,key=lambda x:(-penalty[x],x)):
            row,value,subset = cubic_row(x),rhs[x],1<<x
            while row:
                j = (row&-row).bit_length()-1
                if j not in basis:
                    basis[j]=row,value,subset
                    break
                a,b,c=basis[j]
                row,value,subset=row^a,value^b,subset^c
            else:
                if value:
                    support=[z for z in penalty if subset>>z&1]
                    charge=min(penalty[z] for z in support)
                    paid+=charge
                    for z in support:
                        penalty[z]-=charge
                        if penalty[z]==0:
                            del penalty[z]
                    break
        else:
            return True
    return False


def w48(q,even,zeros):
    e=[1<<i for i in range(6)]
    groups={sum(j for j in e if i==j or even[i|j]==2) for i in e}
    odd=[b+3-2*sum((z&m).bit_count()%2 for m in groups) for z,b in enumerate(even)]
    return solve(48,q,even+odd)


if __name__=="__main__":
    before48 = [(s,sum(counts.values())) for s,counts in profiles()]
    assert [n for _,n in before48]==[0,0,15,0,18,37]
    for sizes,counts in profiles(w48):
        assert not counts, (sizes,counts)
    print("weight 48: all 70 forms excluded")

    expected46 = [(37,106,13,0,0),(47,248,4,0,0),(49,102,0,0,0)]
    deltas = (96,112,120,136,144)
    for missing,expected in zip(MISSING,expected46):
        weights = chart(missing)
        tally = dict.fromkeys(deltas,0)
        for start,dirs in forms(weights):
            for mask in all_forms(start,dirs):
                delta = 64+2*(64-mask.bit_count())
                if delta not in tally:
                    continue
                preliminary = sum(b-4 for z,b in enumerate(weights[64:])
                                  if not ((mask>>z)&1))
                if preliminary<=50:
                    tally[delta]+=1
                    assert not solve(46,mask,weights), (missing,delta,mask)
        assert tuple(tally.values())==expected
    print("weight 46: all 606 forms excluded")

