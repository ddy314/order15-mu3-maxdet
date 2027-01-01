"""Integer checks for the order-51 energy and determinant estimates."""

from fractions import Fraction
from math import isqrt


N = 51
BUDGET = 27  # pure case, Q/9


def mixed():
    edges = (252 - 1 - 3 * (N - 1)) // 9
    assert 6 * (N - 2) >= 252 and 2 * edges < N - 1
    candidates = [(d, u) for u in range(2, 2 * edges + 1)
                  for d in range(1, u) if d * u <= 2 * edges]
    bound = max((d + 1) * (u + 1) for d, u in candidates)
    assert bound == 46 < N
    print("Mixed: maximum projection numerator", bound)


def without_isolates():
    excess = 2 * BUDGET - N
    # (component order, sum of edge norms), omitting unit pairs.
    cells = [(k, w) for k in range(2, excess + 3)
             for w in range(k - 1, BUDGET + 1) if 0 < 2 * w - k <= excess]
    # For k <= 4 the entire opposite exceptional set has size <= 3*excess.
    for k, w in cells:
        if k <= 4:
            gap = N - k * 3 * excess
            assert gap > 0 and gap**2 > 18 * w
    assert [(k, w) for k, w in cells if k > 4] == [(5, 4)]
    assert 2 * 4 - 5 == excess
    assert N - 5 * 5 > 0 and (N - 5 * 5)**2 > 18 * 4
    print("Pure without isolates: no exceptional component survives")


def with_isolates():
    remaining = []
    print("Pure with isolates: d u excess lower_b upper_rank")
    for d in range(2, isqrt(2 * BUDGET) + 1):
        for u in range(max(d + 1, (N + d - 1) // d), 2 * BUDGET // d + 1):
            excess = 2 * BUDGET - d * u
            if d == 2:
                # Two rows agree up to phase on at least N-u coordinates.
                assert 2 * N > 3 * u
                assert (2 * N - 3 * u)**2 > 36 * (1 + excess // 2)
                print(d, u, excess, "agreement obstruction")
                continue
            assert (2 * d - 1) * u < 2 * N
            lower = (u - excess - excess // d + d - 1) // d
            rank = u * u // N
            print(d, u, excess, lower, rank)
            if lower > rank or (lower == rank and d * rank != u):
                continue
            remaining.append((d, u, excess, rank))
    assert remaining == [(3, 18, 0, 6)]
    d, u, _, rank = remaining[0]
    copies = u // (2 * d)
    assert copies == 3 and rank == 2 * copies
    det = N**(N - rank) * (N**2 - (3 * d)**2)**copies
    assert det % 17**45 == 0 and det % 17**46 != 0
    print("Last candidate: valuation 45 at 17")


def envelope():
    t = Fraction(44457514, 100000000)
    assert t**2 < Fraction(2 * 252, N * (N - 1))
    squared = (1 - t / N)**(N - 1) * (1 + (N - 1) * t / N)
    assert squared < Fraction(96271, 100000)**2
    print("Normalized absolute determinant < 0.96271")


if __name__ == "__main__":
    mixed()
    without_isolates()
    with_isolates()
    envelope()
