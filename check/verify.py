#!/usr/bin/env python3
"""Small exact checks for the paper. Python 3 only, less than a minute.

1. The best adversary for few balls, by dynamic programming in exact fractions,
   against the lower and upper bounds of Theorem 1.
2. The one-step inequalities behind Theorems 1 and 2, on all small positions.
3. The one-step inequalities of Sections 6 and 7, on all small positions.
4. The numbers printed in the paper.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import e, exp, factorial, log

LN2, L, H = log(2), log(4), log(1.5)
TINY = 1e-9


def kap(d):
    return min(d * L, 10.6)


def f(x):
    return x * log(x) if x else 0.0


def split(k, d):
    return [k // d + (j < k % d) for j in range(d)]


def draws(s, d, rule):
    """All equally likely destination vectors."""
    if rule == "distinct" and s >= d:
        return list(permutations(range(s), d))
    return list(product(range(s), repeat=d))


def land(x, y, t):
    z = list(x)
    for j, i in enumerate(t):
        z[i] += y[j]
    return z


def positions(balls, bins):
    """All load vectors up to order."""
    def go(rest, parts, cap):
        if parts == 0:
            if rest == 0:
                yield ()
            return
        for a in range(min(rest, cap), -1, -1):
            for tail in go(rest - a, parts - 1, a):
                yield (a,) + tail
    return go(balls, bins, balls)


# 1. The best adversary -------------------------------------------------------

def best(d, rule):
    @lru_cache(None)
    def value(x, r):
        """Largest expected number of moves until r bins are left."""
        if len(x) == r:
            return Q(0)
        top = Q(-1)
        for i in range(len(x)):
            if i and x[i] == x[i - 1]:
                continue
            rest, k = x[:i] + x[i + 1:], x[i]
            y = split(k, d)
            ts = draws(len(rest), d, rule)
            tot = sum(value(tuple(sorted(land(rest, y, t), reverse=True)), r) for t in ts)
            top = max(top, k + tot / len(ts))
        return top
    return value


def uniform_start(n, value, r):
    tot = Q(0)
    for x in positions(n, n):
        ways = factorial(n)
        for a in x:
            ways //= factorial(a)
        orders = factorial(n)
        for a in set(x):
            orders //= factorial(x.count(a))
        tot += Q(ways * orders, n ** n) * value(x, r)
    return tot


def check_best():
    print("1. Best adversary, expected moves down to one bin")
    print("   n d rule         one per bin   random start   all in one bin   forced")
    for d, rule, sizes in ((2, "independent", (4, 6, 8, 10, 12)), (2, "distinct", (4, 6, 8, 10, 12)),
                           (3, "independent", (4, 6, 8)), (3, "distinct", (4, 6, 8))):
        value = best(d, rule)
        for n in sizes:
            for r in range(1, n + 1):
                forced = sum(Q(n, j) for j in range(r + 1, n + 1))
                paid = (n - r) * LN2 + kap(d) * n * sum(1 / s for s in range(r, n))
                flat, rand = value((1,) * n, r), uniform_start(n, value, r)
                assert forced <= flat <= paid / H + TINY
                assert forced <= rand <= (n - 1 + paid) / H + TINY
                for x in positions(n, n):
                    assert forced <= value(x, r) <= (sum(map(f, x)) + paid) / H + TINY
            forced = sum(Q(n, j) for j in range(2, n + 1))
            print(f"  {n:>2} {d} {rule:<12}{float(value((1,) * n, 1)):>10.4f}"
                  f"{float(uniform_start(n, value, 1)):>15.4f}"
                  f"{float(value((n,) + (0,) * (n - 1), 1)):>17.4f}{float(forced):>9.4f}")


# 2 and 3. Single steps -------------------------------------------------------

def jump(rest, y, t, c):
    """The increment of G in a deletion, Section 6, for u(x) = exp(c x) - 1."""
    z, tot = list(rest), 0.0
    for a, j in zip(y, t):
        tot += (exp(c * a) - 1) * (exp(c * z[j]) - 1)
        z[j] += a
    return tot


def check_steps():
    moves = jumps = powers = 0
    for d, n, rule in product((2, 3, 4), range(2, 8), ("independent", "distinct")):
        for bins in range(2, min(n, 6 if d < 4 else 4) + 1):
            for x in positions(n, bins):
                for i in range(bins):
                    if i and x[i] == x[i - 1]:
                        continue
                    k, rest, s = x[i], x[:i] + x[i + 1:], bins - 1
                    y, ts = split(k, d), draws(s, d, rule)
                    assert 2 * sum(a * a for a in y) <= k * k + 1
                    assert f(k) - sum(map(f, y)) >= LN2 * (k - 1) - TINY
                    # Lemma 1 on every outcome, then the means used later
                    charge = first = second = drift = raise_f = mgf = 0.0
                    for t in ts:
                        z, c, c2 = list(rest), 0, 0
                        for a, j in zip(y, t):
                            c += z[j]
                            c2 += z[j] ** 2
                            z[j] += a
                        df = sum(map(f, z)) - sum(map(f, x))
                        assert df + H * k <= LN2 + L * c + TINY
                        charge += c
                        second += c2
                        raise_f += df
                        mgf += exp(c / n)
                        drift += sum(a * a for a in z)
                        moves += 1
                    m, sq = len(ts), sum(a * a for a in x)
                    assert charge / m <= d * n / s + TINY
                    assert second / m <= 2 * d * sq / s + TINY
                    assert raise_f / m + H * k <= LN2 + kap(d) * n / s + TINY
                    assert mgf / m <= exp((e - 1) * d / s) + TINY
                    assert drift / m <= sq + 4 * (n / s) ** 2 + TINY
                    # Section 6, exact in fractions. Here base = exp(a).
                    for base in (Q(51, 50), Q(3, 2)):
                        u = lambda v: base ** v - 1
                        ubar = lambda v: base ** (2 * v) - 1
                        b = [u(v) for v in y]
                        A, P = sum(b), u(k) - sum(b)
                        Abar, Pbar = sum(map(ubar, y)), ubar(k) - sum(map(ubar, y))
                        G, Gbar = sum(map(u, x)), sum(map(ubar, x))
                        assert P >= 0
                        assert A * A <= u(1) * A + 2 * (1 + base) * P
                        mean = meanbar = Q(0)
                        for t in ts:
                            z = land(rest, y, t)
                            J = sum(map(u, z)) - G + P
                            Jbar = sum(map(ubar, z)) - Gbar + Pbar
                            assert J >= 0 and J * J <= d * Jbar
                            mean += J
                            meanbar += Jbar
                            jumps += 1
                        assert G + mean / m <= exp(A / s) * G * (1 + TINY)
                        assert Gbar + meanbar / m <= exp(Abar / s) * Gbar * (1 + TINY)
                    # Theorem 3(d), one deletion
                    if d == 2:
                        w = lambda v, c: exp(c * v) - 1
                        A, Abar = (sum(w(v, c) for v in y) for c in (0.085, 0.17))
                        P = w(k, 0.085) - A
                        for i10 in range(11):
                            zz = i10 / 10
                            assert max(3 * A, Abar) * zz <= 4 * P + 2.27 * zz ** 2 + 0.026
                    # Lemma 5 in floating point
                    for lam, p, mm in ((0.3, 1.25, 1.5), (1.5, 1.1, 3.0), (2.0, 2.0, 2.0)):
                        nu, mu = d * lam, d * lam / p
                        w = lambda v, c: exp(c * v / mm) - 1
                        A = sum(w(v, lam) for v in y)
                        P = w(k, lam) - A
                        Ap = sum(w(v, nu) for v in y)
                        assert Ap <= d * d * exp((d - 1) * lam) * (A + P) * (1 + TINY) + TINY
                        for t in ts:
                            Jm, Jn = (jump(rest, y, t, c / mm) for c in (mu, nu))
                            assert Jm ** p <= d * Jn * (1 + TINY)
                            powers += 1
    print(f"2. Moves, all small positions: {moves} outcomes, none against the paper")
    print(f"3. Potentials, all small positions: {jumps} and {powers} outcomes, none against the paper")


# 4. Numbers ------------------------------------------------------------------

def check_numbers():
    n = 10 ** 6
    inv = [0.0] * (n + 1)
    for j in range(1, n + 1):
        inv[j] = inv[j - 1] + 1 / j
    print("4. A million balls, one per bin, two halves. Moves per ball")
    print("        r   forced   proved mean")
    for r in (500000, 100000, 10000, 1000, 100, 10, 1):
        forced = inv[n] - inv[r]
        proved = ((n - r) / n * LN2 + 2 * L * (inv[n - 1] - inv[r - 1])) / H
        print(f"   {r:>6} {forced:>8.2f} {proved:>12.1f}")
    z = log(n)
    tail = (LN2 + L * ((e - 1) * 2 * (1 + log(n)) + z)) / H
    print(f"   down to one bin, except with probability 1/{n}: {tail:.1f}")
    assert log(0.19) + 1 / (8 * 0.19) <= -1 and 2 / 0.19 < 10.6

    # Theorem 3(a), with r = 1 as the unit and the worst case a = 1/256
    c = 2 * (1 + exp(1 / 256))
    u1, v1 = 256 * (exp(1 / 256) - 1) / 256, 256 * (exp(2 / 256) - 1) / 256
    assert c <= 4.01 and u1 <= 1 / 255 and v1 <= 1 / 127
    sA = u1 + (4.01 / 40 * 2) ** 0.5
    assert sA <= 0.452 and 2.01 * 0.452 + 4.01 / 40 <= 1.01 and 1.01 + 0.008 <= 1.02
    assert exp(1.02) * (1 / 255 + 1 / 250) < 1 / 40
    fail = exp(1.02) / 127 * 250 ** 2
    print(f"   Theorem 3(a): the hand proof gives {fail:.0f} d/r")
    assert fail <= 1400

    # Theorem 3(d)
    u1, v1, B = exp(0.085) - 1, exp(0.17) - 1, 1.105
    assert u1 <= 0.089 and v1 <= 0.186 and v1 <= 3 * u1 and 0.089 ** 2 * 2 <= 0.016
    assert 9 / (4 * 0.996) <= 2.26 and 0.996 * 4.016 <= 4 and 0.996 * 0.016 <= 0.026
    assert 1 / 0.49 <= 2.05 and 0.49 * 4.016 + 2.016 <= 4 and 0.49 * 0.016 + 0.016 <= 0.026
    assert 4 / 3 * 0.47 + 0.757 * 0.501 + 0.009 + 0.089 < B
    assert exp(B) * (0.089 + 0.016) < 0.32
    fail = 6 * (exp(B) - 1) * 0.186 / 0.016 ** 2
    print(f"   Theorem 3(d): the hand proof gives {fail:.0f}/n, and for n = 10^6 no bin with "
          f"{log(1 + 0.32e6) / 0.085:.1f} or more balls")
    assert fail < 8900 and 1 / 0.085 < 11.8 and exp(0.085 * 150) - 1 > 0.32e6

    # Section 8
    assert 9 / 16 / 1639 > exp(-9) and 2 * 256 ** 2 / 4 / 20 < 1639
    print(f"   Theorem 3(a) for n = 10^6, r = n/2, d = 2: at most {512 * log(12501):.0f} balls")


if __name__ == "__main__":
    check_best()
    check_steps()
    check_numbers()
    print("ALL CHECKS PASSED")
