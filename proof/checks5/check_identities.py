"""Coefficient checks for Sections 5, 13 and the fixed six-dimensional models.

Only the formulas from the proof and their character arguments are evaluated.
The cubic moment in Section 5 is an affine expression in four parameters.
"""
from fractions import Fraction
from functools import reduce
from operator import xor

from large_scalar import cases11, cases13, cases15
from nine_nonzero import rank4_28, rank5_24, rank6_24, sing28


def cubic_coefficients(j, d, e, n32):
    weights = list(range(26, 45, 2))
    count = [108+j, 75-j-d-3*e, 28-2*j, 9+2*j+3*d+8*e, j,
             35-j-3*d-6*e, 0, d, 0, e]
    n36 = Fraction(75-2*j-3*d-4*e-n32, 2)
    marked = {28: 57-n32-n36-d-e, 32: n32, 36: n36, 40: d, 44: e}
    cube = 79**3
    for w, number in zip(weights, count):
        value = 7+(-1)**(w//2)*(56-2*w)
        z = marked.get(w, 0)
        cube += (number-z)*value**3+z*(value-16)**3
    assert cube == 1536*(-12+16*j-2*d-8*e+2*(n32-count[3]))


def secant_transfer():
    # Hyperbolic plane, then an elliptic four-space.
    def q(x):
        return ((x & 3) == 3) ^ ((x & 12) == 12) ^ bool(x & 48)

    def polar(x, y):
        return q(x) ^ q(y) ^ q(x ^ y)

    frame = [x for x in range(4, 64, 4) if not q(x)]
    assert len(frame) == 5
    for y in range(64):
        delta = sum(polar(y, 3 ^ f) for f in frame)-polar(y, 1)-polar(y, 2)
        assert delta == 2*q(y)+4*(int(y in [1, 2, *frame])-int(y == 3))


def models():
    nine = [rank6_24(3), rank6_24(1), rank5_24(0), rank5_24(1), rank4_28()]
    nine.extend(sing28(i) for i in range(4))
    yield from ((9, model) for model in nine)
    for m, producer in ((11, cases11), (13, cases13), (15, cases15)):
        yield from ((m, model) for _, model in producer())


def check_model(m, model):
    q, marks, s = model
    def polar(x, y):
        return q(x) ^ q(y) ^ q(x ^ y)
    assert q(0) == 0 and sum(q(x) for x in range(64)) == 36
    assert len(marks) == m and all(z and not q(z) for z in marks)
    assert reduce(xor, marks) == s and s != 0
    for x in range(64):
        char = sum(polar(x, 1 << i) << i for i in range(6))
        assert (char == 0) == (x == 0)
        assert all(polar(x, y) == ((char & y).bit_count() % 2) for y in range(64))
    h = (m-1)//2
    rho = (h+1)//2
    eps = (-1)**(h+1)
    weights = [sum(polar(z, x) for z in marks) for x in range(64)]
    heights = [0]+[(a-h+2*q(x))//2 for x, a in enumerate(weights) if x]
    assert min(heights) >= 0 and sum(heights) == 36+rho
    for p in range(1, 64):
        wd = sum(value*polar(p, x) for x, value in enumerate(heights))
        assert wd == 16+4*q(p)+8*(int(p in marks)+eps*(p == s))


if __name__ == "__main__":
    zero = [0]*4
    cubic_coefficients(*zero)
    for i in range(4):
        unit = zero.copy()
        unit[i] = 1
        cubic_coefficients(*unit)
    secant_transfer()
    fixed = list(models())
    for m, model in fixed:
        check_model(m, model)
    print("Section 5: constant and four coefficients agree")
    print("Section 13: all 64 arguments of the single elliptic transfer agree")
    print(f"Sections 14, 17--25: form, mark counts and (7) agree in {len(fixed)} fixed models")
