"""Exact four-coordinate compression test for quaternary Legendre pairs."""

from collections import Counter
from itertools import product
from math import isqrt


UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def values(p, d):
    """Gaussian entry -> number of assignments to its labeled cosets."""
    assert (p - 1) % d == 0
    k = (p - 1) // d
    # The other seven entries have squared norms >= 1.
    counts = Counter()
    for row in product(UNITS, repeat=k):
        x, y = map(sum, zip(*row))
        for a, b in UNITS:
            if (d*x + a)**2 + (d*y + b)**2 <= 6*p - 5:
                counts[d*x + a, d*y + b] += 1
    return counts


def signature(w):
    """C(0), Re C(1), Im C(1) with C(t) = sum conj(w[j]) w[j+t]."""
    (a, b), (c, d), (e, f), (g, h) = w
    return (sum(x*x + y*y for x, y in w),
            (a + e)*(c + g) + (b + f)*(d + h),
            (a - e)*(d - h) - (b - f)*(c - g))


def profiles(p, choices, target):
    counts, lifts = Counter(), Counter()
    for u, v, w in product(choices, repeat=3):
        last = (target[0] - u[0] - v[0] - w[0],
                target[1] - u[1] - v[1] - w[1])
        if last in choices:
            key = signature((u, v, w, last))
            if key[0] <= 6*p - 2:  # Leave at least 4 for the other side.
                counts[key] += 1
                lifts[key] += choices[u] * choices[v] * choices[w] * choices[last]
    return counts, lifts


def count_pairs(p, d):
    choices = values(p, d)
    left, left_lifts = profiles(p, choices, (0, 0))
    right, right_lifts = profiles(p, choices, (1, 1))
    # Shift 3 is conjugate to 1. The total sum constraint fixes shift 2.
    pairs = assignments = 0
    for key, count in left.items():
        energy, re, im = key
        other = (6*p + 2 - energy, -2*p - re, -im)
        pairs += count * right[other]
        assignments += left_lifts[key] * right_lifts[other]
    return pairs, assignments


def cross_check():
    # Independently sum all four shifts, without the factored formula.
    choices = values(3, 2)
    left, right = Counter(), Counter()
    for w in product(choices, repeat=4):
        total = tuple(map(sum, zip(*w)))
        if total not in ((0, 0), (1, 1)):
            continue
        key = []
        for t in range(4):
            re = im = 0
            for j, (a, b) in enumerate(w):
                c, d = w[(j + t) % 4]
                re += a*c + b*d
                im += a*d - b*c
            key.extend((re, im))
        assert signature(w) == (key[0], key[2], key[3])
        table = left if total == (0, 0) else right
        table[tuple(key)] += 1
    target = (20, 0, -6, 0, -6, 0, -6, 0)
    direct = sum(n * right[tuple(a - b for a, b in zip(target, key))]
                 for key, n in left.items())
    assert direct == count_pairs(3, 2)[0] == 2688


def tiny_lift():
    # For p = 3, k = 1 the cosets are {0} and {1, 2} in each layer.
    # Enumerate both full words before testing the discarded shifts.
    left, right = Counter(), Counter()
    for digits in product(range(4), repeat=8):
        word = [digits[2*(t % 4) + (t % 3 != 0)] for t in range(12)]
        total = tuple(map(sum, zip(*(UNITS[a] for a in word))))
        if total not in ((0, 0), (1, 1)):
            continue
        key = []
        for t in range(1, 12):
            re = im = 0
            for j, a in enumerate(word):
                x, y = UNITS[(word[(j + t) % 12] - a) % 4]
                re += x
                im += y
            key.extend((re, im))
        table = left if total == (0, 0) else right
        table[tuple(key)] += 1
    target = (-2, 0) * 11
    return sum(n * right[tuple(a - b for a, b in zip(target, key))]
               for key, n in left.items())


def main():
    cross_check()
    assert tiny_lift() == 0
    print("At length 12 and index 1, no compressed candidate lifts")
    passed = {}
    print("p  length  index  subgroup_size  compressed_pairs  assignments")
    for k in range(1, 7):
        # The energy argument in README.md excludes all d > 10.
        for d in range(1, 11):
            p = d*k + 1
            if p == 2 or any(p % j == 0 for j in range(2, isqrt(p) + 1)):
                continue
            pairs, assignments = count_pairs(p, d)
            print(p, 4*p, k, d, pairs, assignments)
            if (p, k) == (19, 6):
                assert assignments == 567336960000000000000000
            if pairs:
                passed[p, k] = pairs
    assert passed == {
        (3, 1): 2688, (3, 2): 2688, (5, 2): 16384, (5, 4): 16384,
        (7, 2): 384, (7, 3): 8000, (7, 6): 8000, (11, 5): 257472,
        (13, 4): 1024, (13, 6): 111296, (17, 4): 256, (19, 6): 5376,
    }


if __name__ == "__main__":
    main()
