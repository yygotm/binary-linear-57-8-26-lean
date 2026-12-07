"""Check quadratic forms and scalar pair-product budgets at a word of weight 48."""
from collections import Counter
from itertools import combinations, combinations_with_replacement


def profiles(check=None):
    for sizes in combinations_with_replacement(range(1, 8), 3):
        if sum(sizes) != 9 or 9 - max(sizes) < 3:
            continue
        blocks = [i for i, n in enumerate(sizes) for _ in range(n-1)]
        offsets = (0, sizes[0]-1, sizes[0]+sizes[1]-2)
        masks = [((1 << (n-1))-1) << o for n, o in zip(sizes, offsets)]
        weights = [sum(k + k % 2 for k in ((x & m).bit_count() for m in masks)) for x in range(64)]
        base = sum(1 << x for x, w in enumerate(weights) if w % 4 == 2)
        terms = [sum(1 << x for x in range(64) if (x >> i) & (x >> j) & 1)
                 for i,j in combinations(range(6),2) if blocks[i] != blocks[j]]
        even = {w: sum(1 << x for x in range(1,64) if weights[x] == w) for w in set(weights)}
        forms = [base]
        for t in terms:
            forms += [q ^ t for q in forms]
        counts = Counter()
        for form in forms:
            zeros = 64 - form.bit_count()
            if zeros not in (16,24,28):
                continue
            needed = sum((m & ~form).bit_count() * (w-3) for w,m in even.items())
            if needed <= 31 and (check is None or check(form, weights, zeros)):
                counts[zeros, needed] += 1
        yield sizes, counts


if __name__ == "__main__":
    for sizes, rows in profiles():
        print(sizes, sorted(rows.items()))

