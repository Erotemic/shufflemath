#!/usr/bin/env python3
"""Rigorous root certification for exact rational polynomials (Fractions).

All decision logic is exact rational arithmetic; floats appear only as
seeds (snapped to rationals) and as printed diagnostics.

Tools:
* dominant_bound(poly): tightest r (dyadic bisection) with r^d > sum_{j<d}|a_j|r^j
  => ALL roots satisfy |x| < r (Rouche on |x|=r: monic leading term dominates).
* trace_bound(poly): rho >= |a_{d-1}|/d  (mean-modulus lower bound), exact.
* sturm isolation: exact count + bisection isolation of REAL roots.
* rouche_disk(poly, z0, delta): rigorous single-root containment via Taylor
  shift at complex-rational z0.  If the tail E(w)=sum_{j>=2} t_j w^j is
  dominated on |w|=delta by the linearization g(w)=t_0+t_1 w, and g's zero
  lies in D, then poly has exactly one root in D, modulus in the triangle
  bounds for |z0| +/- delta.  Square roots avoided: |t0| >= max(|re|,|im|)
  (lower), |t1| <= |re|+|im| (upper), both exact Fractions.
"""
from fractions import Fraction as F
import sys


# ---------------------------------------------------------------- complex rats
def cr_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cr_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def cr_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cr_div(a, b):
    den = b[0] * b[0] + b[1] * b[1]
    if den == 0:
        raise ZeroDivisionError
    return ((a[0] * b[0] + a[1] * b[1]) / den,
            (a[1] * b[0] - a[0] * b[1]) / den)


def cr_abs2(a):
    return a[0] * a[0] + a[1] * a[1]


def cr_abs_upper(a):
    """Rational upper bound on |a| (triangle): |re| + |im|."""
    return abs(a[0]) + abs(a[1])


def cr_abs_lower(a):
    """Rational lower bound on |a|: max(|re|, |im|) <= |a|."""
    return max(abs(a[0]), abs(a[1]))


def horner_cr(poly_asc, x):
    acc = (F(0), F(0))
    for c in reversed(poly_asc):
        acc = cr_mul(acc, x)
        acc = (acc[0] + c, acc[1])
    return acc


def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


def poly_divmod(a, b):
    """Ascending division with remainder.  Returns (q, r)."""
    a = a[:]
    db = len(b) - 1
    q = [F(0)] * max(0, len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        if a[i]:
            c = a[i] / b[db]
            if i - db < len(q):
                q[i - db] = c
            for j in range(db + 1):
                a[i - db + j] -= c * b[j]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    if len(a) == 1 and a[0] == 0:
        a = [F(0)]
    return q, a


def poly_deriv(p):
    return [p[j] * F(j) for j in range(1, len(p))]


def taylor_shift(poly_asc, z):
    """t_j coefficients of poly(z + w) = sum t_j w^j (ascending), exact
    complex-rational.  Repeated synthetic division by (x - z)."""
    pc = [(F(c), F(0)) for c in poly_asc]
    ts = []
    while len(pc) > 1:
        bs = [(F(0), F(0))] * len(pc)
        bs[-1] = pc[-1]
        for j in range(len(pc) - 2, -1, -1):
            bs[j] = cr_add(pc[j], cr_mul(z, bs[j + 1]))
        ts.append(bs[0])
        pc = bs[1:]
    ts.append(pc[0])
    return ts


# ---------------------------------------------------------------- bounds
def dominant_bound(poly_asc, verbose=False):
    """Tightest dyadic-bisection r with r^d > sum_{j<d} |a_j| r^j (monic).
    Monotone in r, so bisection is exact.  All roots satisfy |x| < r."""
    d = len(poly_asc) - 1
    assert poly_asc[d] == 1, "monic only"
    mags = [abs(c) for c in poly_asc[:d]]

    def dominates(r):
        rhs = F(0)
        for j in range(d):
            if mags[j]:
                rhs += mags[j] * r ** j
                if rhs >= r ** d:
                    return False
        return r ** d > rhs

    if not dominates(F(1)):
        r = F(1)
        while not dominates(r):
            r *= 2
            if r > F(10) ** 60:
                raise OverflowError
    else:
        r = F(1)
    lo = F(0)
    hi = r
    for _ in range(300):
        mid = (lo + hi) / 2
        if dominates(mid):
            hi = mid
        else:
            lo = mid
        if hi - lo <= hi / F(10) ** 8:
            break
    if verbose:
        print(f"    dominant bound r_hi = {float(hi):.6e}")
    return hi


def trace_bound(poly_asc):
    """rho >= |a_{d-1}|/d (exact rational lower bound)."""
    d = len(poly_asc) - 1
    if d == 0:
        return F(0)
    return abs(poly_asc[d - 1]) / F(d)


def power_sums(poly_asc, M):
    """Newton's identities: p_1..p_M of the roots, exact Fractions.
    Monic ascending a_0..a_d; c_j = a_{d-j}.  Recursion:
    p_m = -(sum_{j=1}^{m-1} c_j p_{m-j} + m c_m)  for m <= d,
    p_m = -(sum_{j=1}^{d} c_j p_{m-j})            for m > d.
    Returns list p with p[m-1] = p_m."""
    d = len(poly_asc) - 1
    assert poly_asc[d] == 1
    c = [poly_asc[d - j] for j in range(1, d + 1)]  # c[j-1] = c_j
    p = []  # p[m-1] = p_m
    for m in range(1, M + 1):
        s = F(0)
        for j in range(1, min(m, d) + 1):
            if j == m:
                s += c[j - 1] * F(m)
            else:
                s += c[j - 1] * p[m - j - 1]
        p.append(-s)
    return p


def rat_root_lower(x, k, steps=100):
    """Largest rational L with L^k <= x (x >= 0 Fraction), via bit-length
    bracketing + bisection."""
    if x == 0:
        return F(0)
    # bracket: x = m/2^e approx; log2(x) in [mb - db - 1, mb - db + 1]
    e = x.numerator.bit_length() - x.denominator.bit_length()
    lo = F(2) ** (e // k - 1)
    hi = F(2) ** (e // k + 2)
    if lo <= 0:
        lo = F(1, 10) ** 400
    while lo ** k > x and lo > F(1, 10) ** 400:  # safety: lo^k <= x
        lo /= 2
    for _ in range(steps):
        mid = (lo + hi) / 2
        if mid ** k <= x:
            lo = mid
        else:
            hi = mid
        if hi - lo <= lo / F(10) ** 10:
            break
    return lo


def powersum_bound(poly_asc, Ms=(2, 4, 8, 16)):
    """rho >= (|p_m|/d)^{1/m} for each m (since |sum z_i^m| <= d rho^m);
    returns the max (exact)."""
    d = len(poly_asc) - 1
    M = max(Ms)
    p = power_sums(poly_asc, M)
    best = F(0)
    for m in Ms:
        if m > len(p):
            continue
        lb = rat_root_lower(abs(p[m - 1]) / F(d), m)
        if lb > best:
            best = lb
    return best


# ---------------------------------------------------------------- Sturm
def sturm_chain(poly_asc):
    """Sturm chain of the SQUAREFREE part: p0 = poly/gcd(poly,poly'),
    p1 = p0', p_{i+1} = -rem(p_{i-1}, p_i)."""
    def poly_gcd(a, b):
        a, b = a[:], b[:]
        while any(b):
            a, b = b, poly_divmod(a, b)[1]
        lead = a[-1]
        return [c / lead for c in a]

    p0 = poly_asc[:]
    g = poly_gcd(p0, poly_deriv(p0))
    if len(g) > 1:
        q, rem = poly_divmod(p0, g)
        assert not any(rem)
        p0 = q
    chain = [p0, poly_deriv(p0)]
    while len(chain[-1]) > 1 or chain[-1][0] != 0:
        r = poly_divmod(chain[-2], chain[-1])[1]
        if len(r) == 1 and r[0] == 0:
            break
        chain.append([-c for c in r])  # NEGATION per Sturm's theorem
        if len(chain) > 80:
            raise RuntimeError("Sturm chain too long")
    return chain


def horner_real(p, x):
    acc = F(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sign_variations(vals):
    v = 0
    prev = None
    for s in vals:
        if s == 0:
            continue
        if prev is not None and s != prev:
            v += 1
        prev = s
    return v


def sturm_count(chain, a, b):
    """Number of distinct real roots in (a, b] (a < b rationals)."""
    Va = sign_variations([(1 if horner_real(p, a) > 0 else
                           (-1 if horner_real(p, a) < 0 else 0))
                          for p in chain])
    Vb = sign_variations([(1 if horner_real(p, b) > 0 else
                           (-1 if horner_real(p, b) < 0 else 0))
                          for p in chain])
    return Va - Vb


def isolate_real_roots(poly_asc, B, rel_stop=F(1, 10) ** 12):
    """Isolate all real roots in [-B, B]; returns [(lo, hi), ...] with
    exactly one root in each (interval convention (lo, hi]).  Bisects until
    each interval width <= B * rel_stop."""
    chain = sturm_chain(poly_asc)
    roots = []
    eps = F(1, 10) ** 40

    def rec(a, b, depth):
        n = sturm_count(chain, a, b)
        if n == 0:
            return
        if b - a <= B * rel_stop or depth >= 120:
            roots.append((a, b))
            return
        mid = (a + b) / 2
        rec(a, mid, depth + 1)
        rec(mid, b, depth + 1)

    rec(-B - eps, F(0), 0)
    rec(F(0), B + eps, 0)
    return roots


# ---------------------------------------------------------------- disk test
def rouche_disk(poly_asc, z0, delta):
    """Rigorous Rouche disk test.  g(w) = t_0 + t_1 w = t_1 (w - w*),
    w* = -t_0/t_1.  On |w| = delta: |g| >= L1 (delta - U_w*), L1 a rational
    LOWER bound on |t_1|, U_w* an UPPER bound on |w*|.  If the Taylor tail
    U_tail = sum_{j>=2} U_j delta^j < L1 (delta - U_w*), then R and g have
    the same zero count in D: exactly one root, modulus in the triangle
    bounds for |z0| +/- delta.  Returns (confirmed, message)."""
    ts = taylor_shift(poly_asc, z0)
    t0, t1 = ts[0], ts[1]
    if t1 == (F(0), F(0)):
        return False, "t1 = 0"
    L1 = cr_abs_lower(t1)          # <= |t1|
    if L1 == 0:
        return False, "L1 = 0 (t1 axis-aligned zero)"
    wstar = cr_div((-t0[0], -t0[1]), t1)
    U_wstar = cr_abs_upper(wstar)  # >= |w*|
    if U_wstar >= delta:
        return False, (f"linearization zero outside disk "
                       f"(|w*| <= {float(U_wstar):.3e} >= delta)")
    tail = F(0)
    for j in range(2, len(ts)):
        if ts[j] != (F(0), F(0)):
            tail += cr_abs_upper(ts[j]) * delta ** j
    lhs = L1 * (delta - U_wstar)
    if tail >= lhs:
        return False, (f"tail not dominated (conservative bounds): "
                       f"tail={float(tail):.3e} lhs={float(lhs):.3e} "
                       f"[try smaller delta]")
    lo_mod = max(F(0), cr_abs_lower(z0) - delta)
    hi_mod = cr_abs_upper(z0) + delta
    return True, (f"exactly one root in D, modulus in "
                  f"[{float(lo_mod):.8e}, {float(hi_mod):.8e}]")


def snap(z, denom=10 ** 18):
    return (F(z.real).limit_denominator(denom), F(z.imag).limit_denominator(denom))


# ---------------------------------------------------------------- self tests
def self_test():
    print("== self tests ==")
    sig = F(1, 10) ** 8
    # 1. six real rational roots at 1e-8 scale
    poly = [F(1)]
    for j in range(1, 7):
        poly = poly_mul(poly, [F(-j) * sig, F(1)])
    rb = dominant_bound(poly)
    tb = trace_bound(poly)
    psb = powersum_bound(poly)
    true_rho = F(6) * sig
    print(f"  test1 deg=6 r_hi={float(rb):.3e} trace_lb={float(tb):.3e} "
          f"powersum_lb={float(psb):.3e} true_rho={float(true_rho):.3e}")
    assert tb <= true_rho < rb
    assert psb <= true_rho
    rl = isolate_real_roots(poly, rb)
    print(f"  test1 Sturm isolated {len(rl)} real roots (expect 6)")
    assert len(rl) == 6
    ok, info = rouche_disk(poly, (F(4) * sig, F(0)), sig / 10)
    print(f"  test1 disk at 4sig: {ok} {info}")
    assert ok
    # 2. complex pair +/- i*sig plus real roots: (x-2sig)(x+sig)(x^2+sig^2)
    poly2 = poly_mul(poly_mul([F(-F(2) * sig), F(1)], [F(sig), F(1)]),
                     [sig * sig, F(0), F(1)])
    rb2 = dominant_bound(poly2)
    ok2, info2 = rouche_disk(poly2, (F(0), sig), sig / 4)
    print(f"  test2 deg=4 r_hi={float(rb2):.3e} disk at i*sig: {ok2} {info2}")
    assert ok2
    n_real = sturm_count(sturm_chain(poly2), -rb2, rb2)
    print(f"  test2 real roots in [-r,r]: {n_real} (expect 2)")
    assert n_real == 2
    # 3. fourteen clustered complex roots (the R_11 regime, ~3e-7 scale)
    sig7 = F(1, 10) ** 7
    poly3 = [F(1)]
    tops = []
    for j in range(7):
        a = sig7 * (100 + j) / 100
        b = a / 2
        poly3 = poly_mul(poly3, [a * a + b * b, F(-2) * a, F(1)])
        tops.append((a, b))
    rb3 = dominant_bound(poly3)
    tb3 = trace_bound(poly3)
    true_rho3 = cr_abs_upper((tops[-1][0], tops[-1][1]))
    true_rho3_low = cr_abs_lower((tops[-1][0], tops[-1][1]))
    psb3 = powersum_bound(poly3)
    print(f"  test3 deg=14 r_hi={float(rb3):.3e} trace_lb={float(tb3):.3e} "
          f"powersum_lb={float(psb3):.3e} "
          f"true_rho~[{float(true_rho3_low):.3e},{float(true_rho3):.3e}]")
    assert tb3 <= true_rho3 and true_rho3_low < rb3
    assert psb3 <= true_rho3
    # roots cluster with spacing ~1e-9 (a_j step 0.01*sig7), so delta must be
    # well below that: use sig7/1000 = 1e-10
    ok3, info3 = rouche_disk(poly3, tops[-1], sig7 / 1000)
    print(f"  test3 disk at top root (delta=1e-10): {ok3} {info3}")
    assert ok3
    # disk test must FAIL at a wrong center (sanity: it is not vacuous)
    bad = (tops[-1][0] * 3, tops[-1][1] * 3)
    ok4, info4 = rouche_disk(poly3, bad, sig7 / 1000)
    print(f"  test3 disk at 3x wrong center: {ok4} ({info4[:60]})")
    assert not ok4
    print("  ALL SELF TESTS PASS")


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        self_test()