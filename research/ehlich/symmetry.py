"""Necessary prime-order symmetry tests for the seven-block Ehlich Gram."""

from math import isqrt


def factors(n):
    """Prime factors with exponents, by trial division."""
    for q in range(2, isqrt(n) + 1):
        exponent = 0
        while n % q == 0:
            exponent += 1
            n //= q
        if exponent:
            yield q, exponent
    if n > 1:
        yield n, 1


def norm_witness(a, p):
    """Find q with odd valuation in a and a power congruent to -1 mod p."""
    for q, exponent in factors(a):
        if exponent % 2 and q != p:
            residue = 1
            for k in range(1, p):
                residue = residue * q % p
                if residue == p - 1:
                    return q, k
                if residue == 1:
                    break
    return None


def scan(n):
    m, rem = divmod(n, 7)
    assert not rem and n % 4 == 3 and isqrt(4 * m - 3)**2 == 4 * m - 3
    rectangle, norm, survivors = [], {}, []
    for p in range(11, m + 1):
        if list(factors(p)) != [(p, 1)]:
            continue
        cycles, residue = divmod(m, p)
        slack = n - 3 - (7 * p - 4) * residue
        if slack < 0:
            rectangle.append(p)
            continue
        # If the fixed-point minimum is forced, there are 7 * cycles
        # moving orbits. Only an odd number gives our norm obstruction.
        if slack < p * (p - 4) and cycles % 2:
            witness = norm_witness(n - 3, p)
            if witness:
                norm[p] = witness
                continue
        survivors.append(p)
    return rectangle, norm, survivors


if __name__ == "__main__":
    for order in (511, 931, 1099, 1687, 1911):
        excluded, witnesses, remaining = scan(order)
        print(f"{order}: rectangle={len(excluded)}, norm={witnesses}, left={remaining}")
        if order == 511:
            assert len(excluded) == 16 and not remaining
            assert witnesses == {73: (127, 18)}
            assert 508 == 4 * 127 and pow(127, 18, 73) == 72
        if order == 931:
            assert remaining == [11, 13, 19]
        if order == 1099:
            assert set(witnesses) == {31, 157}
