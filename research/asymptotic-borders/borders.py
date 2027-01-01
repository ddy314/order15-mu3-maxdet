"""Check the fixed-border construction in Z[omega], then print normalized ratios."""

from itertools import product
from math import exp, log1p


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def eisenstein(exponents):
    """Coordinates in the basis (1, omega) given powers of omega."""
    counts = [0, 0, 0]
    for exponent in exponents:
        counts[exponent % 3] += 1
    a, b, c = counts
    return a - c, b - c


def check(t, width):
    """Check F* B and V* V directly, without a floating DFT."""
    points = list(product(range(3), repeat=2 * t))
    m = len(points)
    root = 3**t
    signs = [(-1)**(t + 1)] + [1] * (2 * t - 1)
    assert 1 <= width <= m

    def quadratic(x):
        return sum(s * a * a for s, a in zip(signs, x)) % 3

    # B and V are stored by columns as exponents. C = V*.
    b = [[(quadratic(x) + dot(a, x)) % 3 for x in points]
         for a in points[:width]]
    v = [[-quadratic([i - j for i, j in zip(y, a)]) % 3 for y in points]
         for a in points[:width]]
    for j in range(width):
        for i, y in enumerate(points):
            got = eisenstein(z - dot(y, x) for x, z in zip(points, b[j]))
            phase = v[j][i]
            assert got == ((-root, 0), (0, -root), (root, root))[phase]
        for k in range(width):
            inner = eisenstein(x - y for x, y in zip(v[j], v[k]))
            assert inner == (m if j == k else 0, 0)


def ratios(t, d):
    m = 9**t
    assert t >= 1 and 1 <= d <= m
    base = -(m + d) * log1p(d / m) / 2
    lower = exp(base + log1p(d / 3**t))
    upper = exp(base + d * log1p((d / m)**0.5))
    assert lower <= upper + 1e-14
    return lower, upper


def check_order_15():
    """Clear denominators in the squared comparison for a BH(9,3) core."""
    assert 6 * 20**2 < 49**2  # sqrt(6) < 49/20
    optimum_squared = 2**22 * 3**20 * 19
    assert 9**9 * (3 * 20 + 49)**12 < 20**12 * optimum_squared


if __name__ == "__main__":
    check_order_15()
    for t in (1, 2):
        check(t, 6)  # Also checks each prefix of the six columns.
    print("d  n  construction  core-cap")
    for d in (1, 2, 6):
        for t in (1, 2, 3, 6, 10):
            lower, upper = ratios(t, d)
            print(f"{d} {9**t+d:>11} {lower:.9f} {upper:.9f}")
