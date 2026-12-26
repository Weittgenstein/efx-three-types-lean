"""Checks the numerical examples of the paper with exact rational arithmetic.

Usage:  python3 scripts/check_examples.py
Only the Python standard library is used.  A bundle is a triple (t, x, q): t goods a, x goods c, q goods b.
Values are normalised so that a good b is worth 1; agent l values a at alpha[l] and c at rho[l].
"""
from fractions import Fraction as F
from itertools import product
from math import ceil


def value(alpha, rho, l, X):
    return alpha[l] * X[0] + rho[l] * X[1] + X[2]


def red(alpha, rho, l, X):
    """Value of X for l after the removal of the good that is cheapest for l (0 for the empty bundle)."""
    prices = [p for p, k in zip((alpha[l], rho[l], F(1)), X) if k]
    return value(alpha, rho, l, X) - min(prices) if prices else F(0)


def is_efx0(alpha, rho, alloc):
    n = len(alloc)
    return all(red(alpha, rho, l, alloc[k]) <= value(alpha, rho, l, alloc[l])
               for l, k in product(range(n), repeat=2) if l != k)


def market(alpha, rho, E, T):
    """lambda, w, the threshold D and the holders at price E."""
    lam = [max(F(1), r / E) for r in rho]
    w = [a / m for a, m in zip(alpha, lam)]
    order = sorted(range(len(alpha)), key=lambda l: -w[l])
    return lam, w, (w[order[T - 1]] if T else None), set(order[:T])


def times(start, step, count):
    return [start + step * k for k in range(count)]


def tau(starts, step, k):
    """Time at which the k-th good of a type is handed out."""
    return sorted(t for s in starts for t in times(s, step, k))[k - 1]


def clock(alpha, rho, E, T, side):
    """Start times of the b-positions and of the c-positions; side[l] is 'b' or 'c'."""
    _, _, D, hold = market(alpha, rho, E, T)
    st = [D if l in hold else F(0) for l in range(len(alpha))]
    return ([s for s, d in zip(st, side) if d == 'b'], [s for s, d in zip(st, side) if d == 'c'])


def status(alpha, rho, E, T, side, Nb, Nc):
    sb, sc = clock(alpha, rho, E, T, side)
    b1, b2 = tau(sb, 1, Nb), tau(sb, 1, Nb + 1)
    c1, c2 = tau(sc, E, Nc), tau(sc, E, Nc + 1)
    verdict = 'P' if b1 > c2 else 'Q' if c1 > b2 else 'compatible'
    return verdict, (b1, b2, c1, c2)


def running_example():
    alpha = [F(5), F(3), F(4), F(5, 2)]
    rho = [F(1, 2), F(4, 5), F(3), F(12, 5)]
    # price 5/2, one good a, 8 goods b, 2 goods c: compatible at level 3
    lam, w, D, hold = market(alpha, rho, F(5, 2), 1)
    assert lam == [1, 1, F(6, 5), 1] and w == [5, 3, F(10, 3), F(5, 2)] and (D, hold) == (5, {0})
    assert status(alpha, rho, F(5, 2), 1, 'bbcb', 8, 2) == ('compatible', (3, 4, F(5, 2), 5))
    assert is_efx0(alpha, rho, [(1, 0, 0), (0, 0, 4), (0, 2, 0), (0, 0, 4)])
    # 9 goods b and 3 goods c: (P) below the price 12/5, (Q) above it
    for k in range(101, 300):
        E = F(k, 100)
        assert market(alpha, rho, E, 1)[2:] == (5, {0})
        if E < F(12, 5):
            assert status(alpha, rho, E, 1, 'bbcc', 9, 3) == ('P', (6, 7, E, E))
        elif E > F(12, 5):
            assert status(alpha, rho, E, 1, 'bbcb', 9, 3) == ('Q', (4, 4, 2 * E, 3 * E))
    E = F(12, 5)
    assert status(alpha, rho, E, 1, 'bbcc', 9, 3)[0] == 'P' and status(alpha, rho, E, 1, 'bbcb', 9, 3)[0] == 'Q'
    # the solution: base of the insertion, one good b left, which may be added to the bundle a
    base = [(1, 0, 0), (0, 0, 5), (0, 2, 0), (0, 1, 3)]
    assert is_efx0(alpha, rho, base)
    assert is_efx0(alpha, rho, [(1, 0, 1), (0, 0, 5), (0, 2, 0), (0, 1, 3)])
    print('running example: ok')


def exchange_example():
    # agents i0, l0 and a third agent; one good a, five goods b, one good c; critical price 2
    alpha, rho, E = [F(4), F(8), F(2)], [F(1, 2), F(4), F(3, 5)], F(2)
    lam, w, D, _ = market(alpha, rho, E, 1)
    assert w == [4, 4, 2] and D == 4 and lam[1] == 2

    def verdict(starts_b, starts_c):
        b1, b2 = tau(starts_b, 1, 5), tau(starts_b, 1, 6)
        c1, c2 = tau(starts_c, E, 1), tau(starts_c, E, 2)
        return 'P' if b1 > c2 else 'Q' if c1 > b2 else 'compatible', (b1, b2, c1, c2)
    assert verdict([D, F(0)], [F(0)]) == ('P', (4, 4, 0, 2))
    assert verdict([F(0), F(0)], [D]) == ('Q', (2, 2, 4, 6))
    assert is_efx0(alpha, rho, [(0, 0, 3), (1, 0, 0), (0, 1, 2)])
    print('exchange example: ok')


def stuck_example():
    alpha, rho = [F(1, 2), F(10)], [F(2, 5), F(2)]
    base = [(1, 0, 0), (0, 1, 0)]
    assert is_efx0(alpha, rho, base)
    assert not is_efx0(alpha, rho, [(1, 0, 1), (0, 1, 0)]) and not is_efx0(alpha, rho, [(1, 0, 0), (0, 1, 1)])
    assert value(alpha, rho, 0, base[1]) < value(alpha, rho, 0, base[0])          # agent 1 is not envious
    assert is_efx0(alpha, rho, [(0, 1, 1), (1, 0, 0)])
    print('stuck base: ok')


if __name__ == '__main__':
    running_example()
    exchange_example()
    stuck_example()
