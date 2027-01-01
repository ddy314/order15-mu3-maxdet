"""Exact small flip experiments on three selected minors of the Sylvester H8."""

from itertools import combinations


def abs_det(matrix):
    """Fraction-free elimination, discarding the sign of row swaps."""
    a = [row[:] for row in matrix]
    n = len(a)
    previous = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(value, previous)
                assert remainder == 0
        previous = a[k][k]
    return abs(a[-1][-1])


def best_by_distance(matrix):
    n = len(matrix)
    positions = [(i, j) for i in range(n) for j in range(n)]
    for distance in range(4):
        best = count = 0
        for flips in combinations(positions, distance):
            for i, j in flips:
                matrix[i][j] *= -1
            det = abs_det(matrix)
            if det > best:
                best, count = det, 0
            count += det == best
            for i, j in flips:
                matrix[i][j] *= -1
        yield best, count


def run():
    indices = range(8)
    h = [[(-1)**bin(i & j).count("1") for j in indices] for i in indices]
    assert abs_det(h) == 8**4
    expected = {
        (0,): [(512, 1), (512, 21), (512, 126), (576, 56)],
        (0, 1): [(128, 1), (128, 12), (160, 12), (128, 264)],
        (0, 2): [(0, 1), (64, 16), (128, 16), (160, 16)],
    }
    for deleted_cols, reference in expected.items():
        d = len(deleted_cols)
        minor = [[h[i][j] for j in indices if j not in deleted_cols]
                 for i in range(d, 8)]
        complement = [[h[i][j] for j in deleted_cols] for i in range(d)]
        scores = list(best_by_distance(minor))
        assert scores[0][0] == 8**(4 - d) * abs_det(complement)
        assert scores == reference
        print(f"delete rows 0..{d-1}, columns {deleted_cols}: {scores}")


if __name__ == "__main__":
    run()
