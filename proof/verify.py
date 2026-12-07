"""Length-57 moment and radical checks used by the paper."""
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


@cache
def krawtchouk_row(n, weight):
    return tuple(
        sum(
            (-1) ** overlap * comb(weight, overlap) * comb(n - weight, degree - overlap)
            for overlap in range(max(0, degree - n + weight), min(weight, degree) + 1)
        )
        for degree in range(n + 1)
    )


def projective_moments(n, dimension, lines):
    return (
        1 << dimension,
        (1 << (dimension - 1)) * n,
        (1 << (dimension - 2)) * n * (n + 1),
        (1 << (dimension - 3)) * (n * n * (n + 3) - 6 * lines),
    )


def shifted_moment(moments, shift, scale, power):
    numerator = sum(
        comb(power, j) * (-shift) ** (power - j) * moments[j]
        for j in range(power + 1)
    )
    numerator -= (-shift) ** power
    quotient, remainder = divmod(numerator, scale ** power)
    assert remainder == 0
    return quotient


def local_moments(n, minimum, scale, tau, lines, residual_lines):
    distinguished_weight = minimum + scale * tau
    residual_length = n - distinguished_weight
    original = projective_moments(n, 8, lines)
    residual = projective_moments(residual_length, 7, residual_lines)

    def difference(power):
        # In a nontrivial pair t_x + t_y = (2*b + w(c) - 2*d)/scale.
        shift = 2 * minimum - distinguished_weight
        residual_numerator = sum(
            comb(power, j) * (-shift) ** (power - j) * 2 ** j * residual[j]
            for j in range(power + 1)
        ) - (-shift) ** power
        quotient, remainder = divmod(residual_numerator, scale ** power)
        assert remainder == 0
        return quotient - shifted_moment(original, minimum, scale, power) + tau ** power

    second, third = difference(2), difference(3)
    assert second % 2 == third % 3 == 0
    return second // 2, third // 3


def check_moments():
    for lines, residual_lines in ((0, 0), (19, 3), (22, 7)):
        for tau in range(16):
            expected = (
                240 - 19 * tau,
                13 * tau * tau - 329 * tau + 1840 + 8 * lines - 32 * residual_lines,
            )
            assert local_moments(57, 26, 2, tau, lines, residual_lines) == expected

def character(frequency, point):
    return (-1) ** ((frequency & point).bit_count() % 2)


def check_delta_128_arithmetic():
    """Numerical identities in the analytic exclusion in proof.md, §17."""
    root = set()
    for w0, high in product(range(28, 45, 4), range(3)):
        length = 27 - 4 * high - w0 // 2
        if length >= 0 and length % 4 == 3:
            root.add((length, w0, high))
    assert root == {(3, 32, 2), (3, 40, 1), (7, 32, 1), (7, 40, 0), (11, 32, 0)}
    assert all(64 * m - m * m != 560 for m in range(58))

    profiles = {}
    for v in (0, 2, 4, 6):
        for parity in (0, 1):
            spectra = [
                tuple(sum(t * character(f, i) for i, t in enumerate(ts)) for f in (1, 2, 3))
                for ts in product(range(parity, 6, 2), repeat=4)
                if sum(ts) == v
            ]
            if spectra:
                profiles[v, parity] = max(4 * (a * a + b * b) for a, b, _ in spectra)
    assert profiles == {(0, 0): 0, (2, 0): 32, (4, 0): 128, (4, 1): 0, (6, 0): 160, (6, 1): 32}

    min_cube = 43 + 26 * 2 + 24 * (4**3 + 2) + 7 * (2 * 3**3 + 2 * 2**3) + 6 * (8**3 + 2)
    assert min_cube == 5253
    assert (6117 - min_cube - 216) // 24 == 27
    d, remainder = divmod(64 * 14 - 14**2 - (26 * 4 + 24 * 4 + 7 * 4 + 6 * 36), 32)
    assert (d, remainder) == (8, 0)
    assert (6117 - min_cube - 60 * d) // 24 == 16
    for tau, odd_pairs, expected in ((8, 32, 24), (9, 31, 31)):
        expense = 240 - 19 * tau - odd_pairs
        base = 13 * tau**2 - 291 * tau + 1360
        assert (expense - base + 7) // 8 == expected
    print("Delta=128 arithmetic: checked")


def check_frame_arithmetic():
    for q0, expected in (
        ((80, 11, 4), (216, 655)),
        ((78, 15, 2), (220, 673)),
        ((77, 17, 1), (222, 682)),
        ((76, 19, 0), (224, 691)),
    ):
        remainder2 = 1143 - sum(n * t**2 for n, t in zip(q0, (1, 3, 5)))
        remainder3 = 6117 - sum(n * t**3 for n, t in zip(q0, (1, 3, 5)))
        assert (remainder2 % 4, remainder3 % 8) == (0, 0)
        assert (remainder2 // 4, remainder3 // 8) == expected
        assert 3 * expected[0] - 200 + 144 > expected[1] - 3 * 26
