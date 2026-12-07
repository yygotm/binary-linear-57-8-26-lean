"""Exact elliptic k=0 certificate. Variables count weights and pairs of weights."""
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement
from math import comb, gcd
from time import perf_counter


def kraw(n, w, j):
    return sum((-1)**i * comb(w,i) * comb(n-w,j-i)
               for i in range(max(0,j-n+w), min(w,j)+1))


def profiles(j):
    # Actual singular columns split by original weight. N has j double columns.
    polys = {n:{w:[kraw(n,w,s) for s in range(n+1)] for w in range(0,n+1,2)}
             for n in (28,57)}
    for d in range(12):
        counts = (108+j, 75-j-d, 28-2*j, 9+2*j+3*d, j, 35-j-3*d, 0, d)
        if min(counts)<0:
            continue
        for m32 in range(min(counts[3],57)+1):
            for m36 in range(min(counts[5],57)+1):
                flags={28:57-m32-m36-d, 32:m32, 36:m36, 40:d}
                if not 0<=flags[28]<=counts[1]:
                    continue
                data=Counter({(0,0):1})
                for i,count in enumerate(counts):
                    w=26+2*i
                    if i%2:
                        m=flags[w]
                        data[w,48-w]+=m
                        data[w,40-w]+=count-m
                    else:
                        data[w,w-12]+=count
                data={p:n for p,n in data.items() if n}
                if sum(n*t for (w,t),n in data.items())!=128*28:
                    continue
                if sum(n*t*t for (w,t),n in data.items())!=64*(28*29+2*j):
                    continue
                if any(value<0 or value%256 for r in range(58) for s in range(29)
                       for value in [sum(n*polys[57][w][r]*polys[28][t][s]
                                         for (w,t),n in data.items())]):
                    continue
                yield d,flags,data


def is_column(p):
    w,t=p
    return int(w>0 and w%4==0 and t==48-w)


def h_transform(p):
    w,t=p
    return 79 if w==0 else 7 + (-1)**(w//2)*(56-2*w) - 16*is_column(p)


def features(p):
    w,t=p
    sign=(-1)**(w//2)
    a,b=57-2*w,28-2*t
    n=(w-26)//4 if sign==-1 else 0
    z=is_column(p)
    return ((z,a), (n,b), (a,256*z), (b,256*n), (sign,-16*sign),
            (sign*a,-16*sign*a), (sign*b,16*sign*b))


def pair_system(data, c):
    # The pair {0,c} is fixed. One variable for each other unordered pair of types.
    kinds=[p for p in data if p!=(0,0)]
    funcs={p:features(p) for p in data}

    def column(i,j):
        out=[int(i==p)+int(j==p) for p in kinds]
        sign=(-1)**((i[0]+j[0]+c[0])//2)
        for a,b in combinations_with_replacement(range(7),2):
            lhs=funcs[i][a][0]*funcs[j][b][0]+funcs[i][b][0]*funcs[j][a][0]
            rhs=funcs[i][a][1]*funcs[i][b][1]+funcs[j][a][1]*funcs[j][b][1]
            out.append(256*lhs-sign*rhs)
        return out

    trivial=column((0,0),c)
    totals=[data[p] for p in kinds]+[0]*28
    rhs=[v-u for v,u in zip(totals,trivial)]
    columns=[]
    for i,j in combinations_with_replacement(kinds,2):
        if any(data[p]-int(p==c)<need for p,need in Counter((i,j)).items()):
            continue
        for axis,n in enumerate((57,28)):
            out=(i[axis]+j[axis]-c[axis])//2
            if not (0<=out<=n-c[axis] and 0<=i[axis]-out<=c[axis]
                    and 0<=j[axis]-out<=c[axis]):
                break
        else:
            columns.append(column(i,j))
    return [list(row) for row in zip(*columns,rhs)]


def normalize(row):
    factor=reduce(gcd,row,0)
    return [v//factor for v in row] if factor else row


def sign_contradiction(rows):
    # Row operations preserve all solutions. Only a sign-definite row certifies rejection.
    a=[normalize(r) for r in rows]
    pos=0
    for j in range(len(a[0])-1):
        pivot=next((i for i in range(pos,len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pos],a[pivot]=a[pivot],a[pos]
        v=a[pos]
        for i,r in enumerate(a):
            if i!=pos and r[j]:
                a[i]=normalize([v[j]*x-r[j]*y for x,y in zip(r,v)])
        pos+=1
        if pos==len(a):
            break
    return any((all(x>=0 for x in r[:-1]) and r[-1]<0) or
               (all(x<=0 for x in r[:-1]) and r[-1]>0) for r in a)


def main():
    start=perf_counter()
    result=Counter()
    for j in (0,1):
        for d,flags,data in profiles(j):
            cube=sum(count*h_transform(p)**3 for p,count in data.items())
            if cube<0:
                result[j,"cube"]+=1
                continue
            c=(34,22)
            assert j==1 and data[c]==1
            assert sign_contradiction(pair_system(data,c))
            result[j,"pair"]+=1
            print("pair contradiction", d, tuple(flags.values()), "cube/1536",cube//1536)
    assert result=={(0,"cube"):23, (1,"cube"):18, (1,"pair"):4}
    print("excluded",sorted(result.items()))
    print("seconds:", round(perf_counter()-start,4))


if __name__=="__main__":
    main()

