"""Check scalar arithmetic and the 11 specified frame profiles in proof3.md."""
from itertools import combinations

LABELS = "ABCDE"
# One letter denotes a doubled frame point, two letters a point off the frame.
# The ordering is that of radical_cosets.py, with A,...,E for 0,...,4.
PROFILES = {
    "53.4": ("A B C D", (2, 2, 2, 2, 1)),
    "54.1a": ("A AB AC", (2, 2, 2, 3, 3)),
    "54.1b": ("A AB BC", (3, 1, 2, 3, 3)),
    "54.1c": ("A AB CD", (3, 2, 2, 2, 3)),
    "54.2a": ("A B AB", (2, 2, 2, 2, 2)),
    "54.2b": ("A B AC", (2, 3, 1, 2, 2)),
    "54.2c": ("A B CD", (3, 3, 1, 1, 2)),
    "54.3": ("A B C", (2, 2, 2, 1, 1)),
    "55.4-4": ("A B", (2, 2, 1, 1, 1)),
    "56.2": ("AB", (1, 1, 2, 2, 2)),
    "56.4": ("A", (2, 1, 1, 1, 1)),
}


def griesmer(k, d):
    return sum((d + (1 << i) - 1) // (1 << i) for i in range(k))


def frames():
    for name, (data, expected) in PROFILES.items():
        entries = data.split()
        a = sum(len(entry) == 1 for entry in entries)
        b = len(entries) - a
        s = 5 + a + b
        assert 62 - s == int(name[:2])
        p = tuple(1 + int(j in entries) + sum(
            len(edge) == 2 and j not in edge for edge in entries) for j in LABELS)
        assert p == expected and all(s >= 2 + 2 * n for n in p)
        print(name, (a, b, s), p)

    for weight in (0, 2, 4):
        for ones in combinations(LABELS, weight):
            for j in LABELS:
                removed = int(j in ones)
                added = sum((i in ones) != (j in ones) for i in LABELS if i != j)
                gain = added - removed
                assert gain == (weight if not removed else 4 - weight)
                assert gain == 2 if weight == 2 else gain >= 0


def residuals():
    assert (griesmer(5, 6), griesmer(4, 6)) == (13, 12)
    moment = 8 * 13 * 14 - 14 * (16 * 13) + 48 * 31
    assert moment == 32 and moment % ((12 - 6) * (12 - 8)) != 0
    assert (griesmer(6, 11), griesmer(6, 7)) == (24, 16)
    assert 32 * 9 > 2**8
    for w, n, d in [(34, 22, 10), (42, 14, 6), (30, 26, 12)]:
        assert (56 - w, 27 - w // 2) == (n, d)
    assert [(26 - w, 12 - w // 2) for w in (14, 18, 22)] == [
        (12, 5), (8, 3), (4, 1)]
    excess = (32 * 26 - 63 * 12) // 2
    assert excess == 38 and excess // 7 < 2**(6 - 2)


def last_cases():
    for n, data in [(56, "AB"), (54, "AB AC DE")]:
        edges = data.split()
        for j in "CDE":
            weight = sum(j in edge for edge in edges)
            assert 2 * n - 112 + 4 * weight == 0
        weight = sum(("A" in edge) != ("B" in edge) for edge in edges)
        assert 2 * n - 104 + 4 * weight == 8
        for size in (1, 2, 4, 8):
            h = 8 // size
            assert 26 + 4 * h in (58, 42, 34, 30)
        excess = (8 * n - 15 * 28) // 4
        assert excess == (7 if n == 56 else 3)
    assert 7 * 32 // 4 == 56 and 56 / 2 == 28
    print("Trade, residual bounds and both balanced-coset cases checked.")


if __name__ == "__main__":
    frames()
    residuals()
    last_cases()
