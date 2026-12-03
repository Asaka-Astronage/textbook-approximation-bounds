"""LDF step response. Enclosures use only the Python standard library."""
import argparse
from dataclasses import dataclass
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction

USE_TAYLOR = False
PREC = 48
DOWN = Context(prec=PREC, rounding=ROUND_FLOOR)
UP = Context(prec=PREC, rounding=ROUND_CEILING)
NEAR = Context(prec=PREC, rounding=ROUND_HALF_EVEN)


@dataclass(frozen=True)
class Interval:
    lo: D
    hi: D

    def __post_init__(self):
        assert self.lo <= self.hi

    def __add__(self, other):
        other = point(other)
        return Interval(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-point(other))

    def __rsub__(self, other):
        return point(other) + (-self)

    def __mul__(self, other):
        other = point(other)
        pairs = [(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(DOWN.multiply(x, y) for x, y in pairs),
                        max(UP.multiply(x, y) for x, y in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = point(other)
        assert other.lo > 0 or other.hi < 0
        return self * Interval(DOWN.divide(D(1), other.hi), UP.divide(D(1), other.lo))

    def power(self, n):
        assert self.lo >= 0 and n >= 0
        result, factor = point(1), self
        while n:
            if n % 2:
                result *= factor
            n //= 2
            if n:
                factor *= factor
        return result

    def exp(self):
        if USE_TAYLOR:
            return Interval(taylor_exp(self.lo).lo, taylor_exp(self.hi).hi)
        # Decimal.exp is correctly rounded to nearest, ties to even. Widen by one ulp.
        return Interval(NEAR.next_minus(NEAR.exp(self.lo)), NEAR.next_plus(NEAR.exp(self.hi)))

    def rounded(self, places):
        unit = D(1).scaleb(-places)
        return f"[{DOWN.quantize(self.lo, unit):f}, {UP.quantize(self.hi, unit):f}]"

    def sign(self):
        return 1 if self.lo > 0 else -1 if self.hi < 0 else 0


def point(value):
    if isinstance(value, Interval):
        return value
    if isinstance(value, Fraction):
        return point(value.numerator) / value.denominator
    assert isinstance(value, (int, str, D))
    return Interval(D(value), D(value))


def box(a, b):
    return Interval(D(a), D(b))


def taylor_exp(x):
    """Enclose exp(x) using only outward-rounded elementary arithmetic."""
    assert D(-16) <= x <= 0
    z = point(x) / 16
    term = total = point(1)
    for j in range(1, 26):
        term = term * z / j
        total += term
    lower = total.lo
    upper = (total + term * z / 26).hi
    return Interval(lower, upper).power(16)


def atan_inv(q):
    # Consecutive alternating partial sums bracket atan(1/q).
    def term(j):
        return Fraction((-1)**j, (2*j+1) * q**(2*j+1))
    s = sum(term(j) for j in range(36))
    return Interval(point(s).lo, point(s + term(36)).hi)


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
LAM = PI * PI
WEIGHT = point(6) / LAM
N = 32


def evaluate(k, t, derivative=False):
    t = point(t)
    assert t.lo > 0
    base = (-LAM * t).exp()
    terms = [base.power(n*n) for n in range(1, N+1)]
    ratio = base.power(2*N+3)
    first = base.power((N+1)**2)
    tail = first / (1 - ratio)
    ldf_remainder = (-k * t).exp()
    if derivative:
        return 6 * (sum(terms) + Interval(D(0), tail.hi)) - k * ldf_remainder
    total = sum(u / (n*n) for n, u in enumerate(terms, 1))
    total += Interval(D(0), (tail / (N+1)**2).hi)
    return ldf_remainder - WEIGHT * total


def root(f, a, b, tol):
    """Strict opposite signs at both endpoints; uniqueness is proved in REPORT.md."""
    a, b, tol = D(a), D(b), D(tol)
    left, right = f(point(a)).sign(), f(point(b)).sign()
    assert left * right == -1
    while UP.subtract(b, a) > tol:
        mid = NEAR.divide(NEAR.add(a, b), D(2))
        sign = f(point(mid)).sign()
        if sign == left:
            a = mid
        elif sign == right:
            b = mid
        else:
            # With a parameter interval the actual root can straddle this midpoint.
            # Accept a smaller box only after certifying its two endpoint signs.
            half = DOWN.divide(tol, D(2))
            lo = max(a, DOWN.subtract(mid, half))
            hi = min(b, UP.add(mid, half))
            assert f(point(lo)).sign() == left and f(point(hi)).sign() == right
            return Interval(lo, hi)
    return Interval(a, b)


def extrema(k, tol, single=False):
    derivative = lambda t: evaluate(k, t, True)
    early = root(derivative, '.002', '.04', tol)
    if single:
        return early, evaluate(k, early)
    late = root(derivative, '.05', '.25', tol)
    return early, evaluate(k, early), late, evaluate(k, late)


def balance(k):
    a, top, b, bottom = extrema(k, '2e-19')
    return top + bottom


def elementary_checks():
    """Small rational certificates for the hand bounds; no call to Decimal.exp."""
    Q = Fraction
    pi_lo, pi_hi = Q("3.1415926"), Q("3.1415927")
    assert point(pi_lo).hi < PI.lo and PI.hi < point(pi_hi).lo
    lam_lo, lam_hi = pi_lo**2, pi_hi**2

    def exp_base(z, upper):
        # Taylor at 0. The remainder after an odd/even degree has known sign.
        term = total = Q(1)
        for j in range(1, (24 if upper else 23) + 1):
            term *= -z / j
            total += term
        unit = 10**14
        rounded = -((-total * unit) // 1) if upper else (total * unit) // 1
        return Q(rounded, unit)

    def calculate(k, a, b, derivative):
        u = exp_base(lam_hi * b, False)
        v = exp_base(lam_lo * a, True)
        g_lo = exp_base(k * b, False)
        g_hi = exp_base(k * a, True)
        m = 10
        assert 0 < u <= v < 1
        tail = v**((m+1)**2) / (1 - v**(2*m+3))
        if derivative:
            return (6 * sum(u**(n*n) for n in range(1, m+1)) - k*g_hi,
                    6 * (sum(v**(n*n) for n in range(1, m+1)) + tail) - k*g_lo)
        low_sum = sum(u**(n*n) / (n*n) for n in range(1, m+1))
        high_sum = sum(v**(n*n) / (n*n) for n in range(1, m+1))
        return (g_lo - 6 / lam_lo * (high_sum + tail/(m+1)**2),
                g_hi - 6 / lam_hi * low_sum)

    # k, time interval, derivative?, strict enclosing interval.
    rows = [
        ('15', '.01182', '.01182', True, '.0052', '.0053'),
        ('15', '.01184', '.01184', True, '-.0042', '-.0041'),
        ('15', '.1775', '.1775', True, '-.00047', '-.00045'),
        ('15', '.1777', '.1777', True, '.00057', '.00059'),
        ('15', '.01182', '.01184', False, '.1698', '.1704'),
        ('15', '.1775', '.1777', False, '-.0361', '-.0355'),
        ('15', '.01183', '.01183', False, '.17009', '.17011'),
        ('22.1126', '.00565', '.00565', False, '.1200', '.1201'),
        ('22.1126', '.1027', '.1027', False, '-.1201', '-.1200'),
    ]
    for k, a, b, derivative, lower, upper in rows:
        lo, hi = calculate(Q(k), Q(a), Q(b), derivative)
        assert Q(lower) < lo <= hi < Q(upper), (k, a, b, derivative)
    print("Rational Taylor checks:", len(rows), "passed")


def main():
    elementary_checks()
    print("pi", PI.rounded(34))
    a, top = extrema(LAM, '2e-15', single=True)
    print("pi²   tau+, H+", a.rounded(12), top.rounded(12))
    k_lo, k_hi = D('22.112607113650'), D('22.112607113655')
    for k, expected in [(k_lo, 1), (k_hi, -1)]:
        bal = balance(point(k))
        print(f"k={k}  H+ + H-", bal.rounded(17))
        assert bal.sign() == expected

    for label, k, tol in [('15', point(15), '2e-16'),
                          ('k*', box(k_lo, k_hi), '2e-13')]:
        a, top, b, bottom = extrema(k, tol)
        z = root(lambda t: evaluate(k, t), '.02', '.15', tol)
        print(label, 'tau+, H+', a.rounded(12), top.rounded(12))
        print(label, 'zero', z.rounded(12))
        print(label, 'tau-, H-', b.rounded(12), bottom.rounded(12))
        if label == '15':
            assert top.lo > bottom.lo.copy_negate()
            assert D('.17010006886') < top.lo <= top.hi < D('.17010006887')
        else:
            opposite = -bottom
            best = Interval(max(top.lo, opposite.lo), min(top.hi, opposite.hi))
            print('E(k*)', best.rounded(12))
            assert D('.120052059071') < best.lo <= best.hi < D('.120052059073')
    for t, sign in [('.00565', 1), ('.1027', -1)]:
        h = evaluate(point('22.1126'), t)
        print('two-time witness', t, h.rounded(10))
        assert (sign * h).lo > D('.12')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--taylor', action='store_true',
                        help='replace Decimal.exp with a Taylor enclosure')
    USE_TAYLOR = parser.parse_args().taylor
    main()
