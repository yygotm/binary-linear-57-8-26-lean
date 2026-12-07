"""Necessary quadratic-form constraints at a word of weight 46."""
from collections import Counter
from itertools import combinations
from time import perf_counter

MISSING = [(1,2,4,8),(1,2,3,4),(1,2,4,7)]
MON = [m for m in range(64) if m.bit_count() <= 2]


def chart(missing):
    cols = [j for j in range(1,16) if j not in missing]
    pivots, kernel, odd = {}, [], None
    for j,a in enumerate(cols):
        word = 1 << j
        while a:
            i = a.bit_length()-1
            if i not in pivots:
                pivots[i] = (a,word)
                break
            p,r = pivots[i]
            a,word = a^p,word^r
        else:
            if word.bit_count()%2:
                if odd is None:
                    odd = word
                    continue
                word ^= odd
            kernel.append(word)
    assert len(kernel)==6 and odd is not None
    words = [0]
    for v in kernel+[odd]:
        words += [w^v for w in words]
    return [w.bit_count() for w in words]


def affine_solutions(equations, dimension):
    piv = {}
    for coeff,rhs in equations:
        while coeff:
            i = coeff.bit_length()-1
            if i not in piv:
                piv[i] = coeff,rhs
                break
            a,b = piv[i]
            coeff,rhs = coeff^a,rhs^b
        else:
            if rhs:
                return
    free = [1<<i for i in range(dimension) if i not in piv]
    def lift(x, homogeneous):
        for i,(a,b) in sorted(piv.items()):
            if ((a&x).bit_count()%2) ^ (b and not homogeneous):
                x ^= 1<<i
        return x
    yield lift(0,False), [lift(a,True) for a in free]


def forms(weights):
    rows = [sum(1<<i for i,m in enumerate(MON) if z&m==m) for z in range(64)]
    terms = [sum(1<<z for z in range(64) if z&m==m) for m in MON]
    def values(coeff):
        out = 0
        for i,t in enumerate(terms):
            if coeff>>i & 1:
                out ^= t
        return out
    eqs = [(rows[z],1) for z in range(64) if weights[64+z]==3]
    for start,dirs in affine_solutions(eqs,len(MON)):
        yield values(start), [values(d) for d in dirs]


def all_forms(start, dirs):
    q = start
    yield q
    for i in range(1,1<<len(dirs)):
        q ^= dirs[(i&-i).bit_length()-1]
        yield q


def run(check=None):
    for missing in MISSING:
        weights = chart(missing)
        groups = {b:sum(1<<z for z in range(64) if weights[64+z]==b)
                  for b in set(weights[64:])}
        counts = Counter()
        for start,dirs in forms(weights):
            for q in all_forms(start,dirs):
                delta = 64+2*(64-q.bit_count())
                if delta not in (96,112,120,136,144):
                    continue
                cost = sum((b-4)*(m & ~q).bit_count() for b,m in groups.items())
                if cost<=50 and (check is None or check(q,weights,delta,cost)):
                    counts[delta,cost]+=1
            print("free",len(dirs))
        print(missing,sorted(counts.items()),flush=True)


if __name__=="__main__":
    run()

