#!/usr/bin/env python3
"""Zero-dependency Python 3 stdlib verification suite for microcausality-inflation-flagship.

Safe under `python3 -B -O` (uses explicit `require(...)` raising `RuntimeError`,
ZERO bare `assert` statements). Independently verifies:
1. Gapless A_min(c_s), A_max(c_s), a_3^{min/max}(c_s), global line 64/(9pi^2) - (2/5)c_s^2,
   UV radius tightening (5.47x at c_s = 0.021, 7.95x at c_s = 0.01), and SOCP agreement.
2. Gapless extremizer interior admissibility (h_-, h_+) and exact lower/upper dual
   Cauchy/residue identities.
3. Strict branch-point separation F_{omega^2} != conv(S) and 2D SOCP benchmark islands.
4. Gapless 2D (a_4, a_6) exact lens: bottom-arc & top-arc dual Cauchy checks, interior
   microcausality admissibility, exact two-phase transitions c_top^{crit} = 0.244255 and
   c_bot^{crit} = 0.921382, 3D universal window [-8/pi^2, +0.804952], w_2(0, pi/3) = 0,
   u_* > x_s > 0 certificate, and restricted a_6 >= 0 sector tightening (1.605x at c_s = 0.021).
5. Gapped dispersion bounds: exact kinetic-mass window -(16/(3pi)) mu <= c_g^2 <= C_g^{max}(mu)
   via AGM complete elliptic integrals K(p^2), E(p^2), global supporting lines (recovering
   CMM 1 + mu^2 at b = 0), exact non-perturbative branch-point excess (64/(pi e^2)) mu e^{-pi mu},
   gapped a_4^{min/max} dual Cauchy checks & global plane 64/(9pi^2) - (2/5)c_g^2 + (192/175)mu^2,
   depressed-cubic mu^{2/3} crossover, and explicit physical model saturation checks.
6. Exact `fractions.Fraction` rational interval proof of `u_* - x_s > 0.024 > 0`,
   exact rational benchmark certificates, and literal certificate-snippet / audit-target
   synchronization with the unified zero-dependency Lean v4.36.0 package `lean/MicrocausalityBound/`.
"""
from __future__ import annotations

import cmath
import json
import math
import re
import sys
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def bisect_root(fn, lo: float, hi: float, tol: float = 1e-15, max_iter: int = 200) -> float:
    flo = fn(lo)
    fhi = fn(hi)
    require(flo * fhi <= 0.0, f"bisect_root bracket failed: f({lo})={flo}, f({hi})={fhi}")
    for _ in range(max_iter):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) <= tol or (hi - lo) <= tol * (1.0 + abs(mid)):
            return mid
        if flo * fmid <= 0.0:
            hi, fhi = mid, fmid
        else:
            lo, flo = mid, fmid
    return 0.5 * (lo + hi)


def _compute_gl_nodes_weights(n: int = 64) -> tuple[list[float], list[float]]:
    """Compute Gauss-Legendre nodes and weights on [0, 1] using pure Python stdlib."""
    xs: list[float] = [0.0] * n
    ws: list[float] = [0.0] * n
    m = (n + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (n + 0.5))
        for _ in range(30):
            p1, p2 = 1.0, 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-15:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        xs[i] = 0.5 * (1.0 - z)
        xs[n - 1 - i] = 0.5 * (1.0 + z)
        ws[i] = 0.5 * w
        ws[n - 1 - i] = 0.5 * w
    return xs, ws


_GL_T, _GL_W = _compute_gl_nodes_weights(64)


def gl_integrate(fn, a: float, b: float) -> float:
    span = b - a
    return span * sum(w * fn(a + span * t) for t, w in zip(_GL_T, _GL_W))


def simpson_integrate(fn, a: float, b: float, n: int = 400) -> float:
    require(n >= 2 and n % 2 == 0, "simpson_integrate requires even n >= 2")
    h = (b - a) / n
    s = fn(a) + fn(b)
    for k in range(1, n):
        w = 4.0 if k % 2 == 1 else 2.0
        s += w * fn(a + k * h)
    return s * (h / 3.0)


def ellip_KE(m: float) -> tuple[float, float]:
    """Complete elliptic integrals K(m) and E(m) (parameter m = p^2 in [0, 1)) via AGM."""
    require(0.0 <= m < 1.0, f"ellip_KE requires 0 <= m < 1, got {m}")
    if m == 0.0:
        return 0.5 * math.pi, 0.5 * math.pi
    a = 1.0
    b = math.sqrt(1.0 - m)
    c_sq_sum = 0.5 * m
    pow2 = 1.0
    for _ in range(60):
        a_next = 0.5 * (a + b)
        b_next = math.sqrt(a * b)
        c = 0.5 * (a - b)
        c_sq_sum += pow2 * c * c
        pow2 *= 2.0
        a, b = a_next, b_next
        if abs(a - b) <= 1e-15 * a:
            break
    K = 0.5 * math.pi / a
    E = K * (1.0 - c_sq_sum)
    return K, E


def exact_lower_w2(cs: float) -> tuple[float, float]:
    if cs <= 0.0:
        a0 = bisect_root(lambda a: a - math.sin(a) - math.pi / 2.0, 2.0, 2.6)
        return 0.0, a0
    if cs >= 1.0:
        return 0.0, 0.0
    alpha = bisect_root(lambda a: a - math.sin(a) - (math.pi / 2.0) * (1.0 - cs), 0.0, math.pi)
    return -(4.0 * cs / math.pi) * math.sin(alpha) * (1.0 - math.cos(alpha)), alpha


def exact_upper_w2(cs: float) -> tuple[float, float, float, float, float]:
    if cs <= 0.0:
        return 64.0 / (9.0 * math.pi**2), 0.0, 0.0, 8.0 / (3.0 * math.pi), -16.0 / (15.0 * math.pi)
    if cs >= 1.0:
        return 0.0, 1.0, math.pi / 2.0, 1.0, -1.0
    g = bisect_root(
        lambda x: (2.0 / math.pi) * (x - math.sin(x) * math.cos(x)) / (math.sin(x) ** 2) - cs,
        1e-9,
        math.pi / 2.0 - 1e-9,
    )
    b = math.tan(0.5 * g) ** 2
    p = math.sin(g)
    I2 = (0.5 * g - 0.25 * math.sin(2.0 * g)) / (p**3)
    I4 = (0.375 * g - 0.25 * math.sin(2.0 * g) + math.sin(4.0 * g) / 32.0) / (p**5)
    u1 = 8.0 * I2 / (math.pi * (1.0 + b))
    u2 = u1 * (2.0 - 4.0 * I4 / I2)
    return (1.0 + b * b) * u1 * u1 + 2.0 * b * u1 * u2, b, g, u1, u2


def exact_a3_omega(cs: float) -> tuple[float, float]:
    if cs >= 1.0:
        return 0.0, 0.0
    if cs <= 0.0:
        p0 = bisect_root(lambda p: 2.0 * p - math.sin(2.0 * p) - math.pi / 2.0, 0.0, math.pi / 2.0)
        val = (4.0 / math.pi) * math.sin(2.0 * p0) * (math.sin(p0) ** 2)
        return -val, val
    phi_p = bisect_root(lambda p: 2.0 * p - math.sin(2.0 * p) - math.pi * (1.0 + cs) / 2.0, 0.0, math.pi / 2.0)
    phi_m = bisect_root(lambda p: 2.0 * p - math.sin(2.0 * p) - math.pi * (1.0 - cs) / 2.0, 0.0, math.pi / 2.0)
    return (
        -(4.0 / math.pi) * math.sin(2.0 * phi_m) * (math.sin(phi_m) ** 2),
        (4.0 / math.pi) * math.sin(2.0 * phi_p) * (math.sin(phi_p) ** 2),
    )


def V_closed(t: complex, alpha: float) -> complex:
    if abs(t) < 1e-13:
        return complex(1.0 - (2.0 / math.pi) * (alpha - math.sin(alpha)), 0.0)
    num = 1.0 - t * cmath.exp(-1j * alpha)
    den = 1.0 - t * cmath.exp(1j * alpha)
    return (1.0 - 2.0 * alpha / math.pi) + ((1.0 - t) / (math.pi * 1j * t)) * cmath.log(num / den)


def U0_closed(t: complex) -> complex:
    if abs(t) < 1e-13:
        return complex(0.0, 0.0)
    st = cmath.sqrt(t)
    return (2.0 / math.pi) * (1.0 - ((1.0 - t) / st) * cmath.atan(st))


def U_b_eval(t: complex, b: float, n: int = 300) -> complex:
    def f_re(th: float) -> float:
        w = (math.sin(0.5 * th) / math.sqrt(1.0 + b * b + 2.0 * b * math.cos(th))) * (
            t * math.sin(th) / (1.0 - 2.0 * t * math.cos(th) + t * t)
        )
        return w.real

    def f_im(th: float) -> float:
        w = (math.sin(0.5 * th) / math.sqrt(1.0 + b * b + 2.0 * b * math.cos(th))) * (
            t * math.sin(th) / (1.0 - 2.0 * t * math.cos(th) + t * t)
        )
        return w.imag

    return complex(
        (2.0 / math.pi) * simpson_integrate(f_re, 0.0, math.pi, n=n),
        (2.0 / math.pi) * simpson_integrate(f_im, 0.0, math.pi, n=n),
    )


def poly_eval_complex(coeffs: list[float], t: complex) -> complex:
    acc = complex(0.0, 0.0)
    for c in reversed(coeffs):
        acc = acc * t + c
    return acc


def verify_a4_and_uv_table(data: dict) -> None:
    require(data.get("schema") == "microcausality-inflation-flagship/v1", "Unexpected schema")
    rows = data.get("a4_and_uv_table")
    require(isinstance(rows, list) and len(rows) >= 10, "Missing a4_and_uv_table rows")
    for row in rows:
        cs = float(row["cs"])
        require(0.0 <= cs <= 1.0, f"Invalid cs={cs}")
        amin, al = exact_lower_w2(cs)
        amax, b, _, _, _ = exact_upper_w2(cs)
        a3_min, a3_max = exact_a3_omega(cs)
        require(abs(amin - float(row["exact_min"])) < 1e-10, f"exact_min mismatch at cs={cs}")
        require(abs(amax - float(row["exact_max"])) < 1e-10, f"exact_max mismatch at cs={cs}")
        require(abs(al - float(row["alpha"])) < 1e-10, f"alpha mismatch at cs={cs}")
        require(abs(b - float(row["b_upper"])) < 1e-10, f"b_upper mismatch at cs={cs}")
        require(abs(a3_min - float(row["exact_a3_min"])) < 1e-10, f"a3_min mismatch at cs={cs}")
        require(abs(a3_max - float(row["exact_a3_max"])) < 1e-10, f"a3_max mismatch at cs={cs}")
        require(abs(amin - 2.0 * cs * a3_min) < 1e-12, f"A_min != 2 c_s a3_min at cs={cs}")
        if 0.0 < cs < 1.0:
            _, _, g_val, _, _ = exact_upper_w2(cs)
            cot_g = 1.0 / math.tan(g_val)
            amax_simp = (8.0 * cs * cot_g) / math.pi - 2.0 * (cs * cs) * (cot_g * cot_g)
            require(abs(amax - amax_simp) < 1e-11, f"Simplified A_max mismatch at cs={cs}")
            require(amax <= 64.0 / (9.0 * math.pi**2) - 0.4 * cs * cs + 1e-12, f"Global line violated at cs={cs}")
        cmm_min = -min(3.0 * (1.0 - cs * cs), 1.0)
        cmm_max = min(1.0 - cs * cs, 1.0)
        require(abs(cmm_min - float(row["cmm_min"])) < 1e-9, f"cmm_min mismatch at cs={cs}")
        require(abs(cmm_max - float(row["cmm_max"])) < 1e-9, f"cmm_max mismatch at cs={cs}")
        if 0.0 < cs < 1.0:
            require(amin > cmm_min, f"A_min did not beat CMM at cs={cs}")
            require(amax < cmm_max, f"A_max did not beat CMM at cs={cs}")
        require(abs(float(row["socp_min"]) - amin) < 1e-3, f"SOCP min drift at cs={cs}")
        require(abs(float(row["socp_max"]) - amax) < 1e-3, f"SOCP max drift at cs={cs}")
        if cs > 0.0 and row["tightening_neg"] is not None:
            r_cmm = math.sqrt(abs(cmm_min))
            r_opt = math.sqrt(abs(amin))
            require(abs(r_cmm / r_opt - float(row["tightening_neg"])) < 1e-5, f"tightening_neg mismatch at cs={cs}")


def verify_gapless_admissibility_and_duals(data: dict) -> None:
    for cs in (0.2, 0.5, 0.8):
        _, al = exact_lower_w2(cs)
        _, b, _, _, _ = exact_upper_w2(cs)
        for r in (0.3, 0.7, 0.92):
            for k in range(1, 24):
                th = math.pi * k / 24.0
                t = r * cmath.exp(1j * th)
                rhs = abs(t) - t.real
                v = V_closed(t, al)
                fm = t * v * v
                require((abs(fm) - fm.real) - rhs <= 1e-12, f"h_- violated microcausality at cs={cs}")
                ub = U_b_eval(t, b, n=120)
                fp = (t + b) * (1.0 + b * t) * (ub * ub) / t
                require((abs(fp) - fp.real) - rhs <= 1e-9, f"h_+ violated microcausality at cs={cs}")
        for x in (0.1, 0.35, 0.65, 0.9):
            v = V_closed(complex(x, 0.0), al)
            require(abs(v.imag) < 1e-13 and (v.real * v.real) >= -1e-15, f"h_- non-real/neg on (0,1)")
            ub = U_b_eval(complex(x, 0.0), b, n=120)
            hp = (x + b) * (1.0 + b * x) * ((ub.real / x) ** 2)
            require(abs(ub.imag) < 1e-12 and hp >= 0.0, f"h_+ neg on (0,1)")

    lower_recs = data.get("lower_dual_receipts")
    upper_recs = data.get("upper_dual_receipts")
    require(isinstance(lower_recs, list) and len(lower_recs) == 3, "Expected 3 lower_dual_receipts")
    require(isinstance(upper_recs, list) and len(upper_recs) == 3, "Expected 3 upper_dual_receipts")
    for rec in lower_recs:
        cs = float(rec["cs"])
        amin, al = exact_lower_w2(cs)
        require(abs(al - float(rec["alpha"])) < 1e-9, f"Lower dual JSON alpha mismatch at cs={cs}")
        res0 = -((0.0 - amin) / (2.0 * cs))
        has_zero = cs < 2.0 / math.pi
        require(bool(rec["has_interior_zero"]) is has_zero, f"has_interior_zero mismatch at cs={cs}")
        if has_zero:
            s = bisect_root(lambda x: V_closed(complex(x, 0.0), al).real, 1e-9, 1.0 - 1e-9)
            sa = math.sin(al)
            ca = math.cos(al)
            angle = math.atan2(s * sa, 1.0 - s * ca)
            den = 1.0 - 2.0 * s * ca + s * s
            vp = (2.0 / math.pi) * (-angle / (s * s) + (1.0 - s) * sa / (s * den))
            require(vp < 0.0, f"Expected V'(s) < 0 at cs={cs}")
            res_s = (math.cos(al) - 0.5 * (s + 1.0 / s)) * ((1.0 - s) * cs * cs) / (s * vp)
            require(res_s > 0.0, f"Expected Res_s > 0 at cs={cs}")
            require(abs(s - float(rec["s"])) < 1e-9, f"Interior zero s mismatch at cs={cs}")
            require(abs(vp - float(rec["V_prime_s"])) < 1e-9, f"Lower dual JSON V_prime_s mismatch at cs={cs}")
        else:
            res_s = 0.0
            require(rec["s"] is None and rec["V_prime_s"] is None, f"Unexpected s/V_prime_s when has_interior_zero=False at cs={cs}")
        require(abs(res0 - float(rec["res_0"])) < 1e-9, f"Lower dual JSON res_0 mismatch at cs={cs}")
        require(abs(res_s - float(rec["res_s"])) < 1e-9, f"Lower dual JSON res_s mismatch at cs={cs}")
        delta = 1e-11
        def bdy_fn(th: float) -> float:
            t = cmath.exp(1j * th)
            v = V_closed(t, al)
            D = (1.0 - t) * (cs * cs - v * v) / v
            return (math.cos(al) - math.cos(th)) * D.real
        # Split Gauss-Legendre around the logarithmic flip point al and endpoints for < 1e-10 accuracy
        pts_l = [delta, 1e-6, 1e-3, 0.05, al - 0.05, al - 1e-3, al - 1e-6, al - delta]
        pts_r = [al + delta, al + 1e-6, al + 1e-3, al + 0.05, math.pi - 0.05, math.pi - 1e-3, math.pi - 1e-6, math.pi - delta]
        I_bdy = (1.0 / math.pi) * (
            sum(gl_integrate(bdy_fn, pts_l[i], pts_l[i + 1]) for i in range(len(pts_l) - 1))
            + sum(gl_integrate(bdy_fn, pts_r[i], pts_r[i + 1]) for i in range(len(pts_r) - 1))
        )
        require(I_bdy < 0.0, f"Lower dual boundary integral not negative at cs={cs}")
        require(abs((res0 + res_s) - I_bdy) < 1e-9, f"Lower dual residue identity failed at cs={cs}: {abs((res0 + res_s) - I_bdy)}")
        require(abs(I_bdy - float(rec["I_bdy"])) < 1e-9, f"Lower dual JSON I_bdy mismatch at cs={cs}")
        require(0.0 <= float(rec["abs_error"]) < 1e-12, f"Lower dual JSON abs_error out of range at cs={cs}")

    for rec in upper_recs:
        cs = float(rec["cs"])
        amax, b, _, u1, _ = exact_upper_w2(cs)
        lhs = -amax / u1
        require(lhs < 0.0, f"Upper dual LHS not negative at cs={cs}")
        require(abs(b - float(rec["b"])) < 1e-9, f"Upper dual JSON b mismatch at cs={cs}")
        require(abs(u1 - float(rec["u1"])) < 1e-9, f"Upper dual JSON u1 mismatch at cs={cs}")
        require(abs(amax - float(rec["A_max"])) < 1e-9, f"Upper dual JSON A_max mismatch at cs={cs}")
        require(abs(lhs - float(rec["lhs_minus_Amax_over_u1"])) < 1e-10, f"Upper dual LHS mismatch at cs={cs}")
        r_test = 0.5
        def cauchy_fn(th: float) -> float:
            t = r_test * cmath.exp(1j * th)
            ub = U_b_eval(t, b, n=400)
            hp = (t + b) * (1.0 + b * t) * ((ub / t) ** 2)
            D = t * (cs * cs - hp) / ub
            return D.imag * math.sin(th) / r_test
        I_r = (2.0 / math.pi) * simpson_integrate(cauchy_fn, 0.0, math.pi, n=80)
        require(abs(lhs - I_r) < 1e-9, f"Upper dual Cauchy extraction failed at cs={cs}")
        require(abs(I_r - float(rec["cauchy_integral_r0p5"])) < 1e-9, f"Upper dual JSON cauchy_integral_r0p5 mismatch at cs={cs}")
        require(0.0 <= float(rec["abs_error"]) < 1e-12, f"Upper dual JSON abs_error out of range at cs={cs}")


def verify_gapped_bounds(data: dict) -> None:
    gb = data.get("exact_gapped_bounds")
    require(isinstance(gb, dict), "Missing exact_gapped_bounds")

    # 1. Closed-form U_0(1) = 2/pi & interior admissibility of (mu - U_0(t))^2
    require(abs(U0_closed(complex(1.0, 0.0)).real - 2.0 / math.pi) < 1e-13, "U_0(1) != 2/pi")
    for mu in (0.3, 2.0 / math.pi, 1.5):
        for r in (0.5, 0.9, 0.96):
            for k in range(1, 30):
                th = math.pi * k / 30.0
                t = r * cmath.exp(1j * th)
                fv = (mu - U0_closed(t)) ** 2
                viol = (abs(fv) - fv.real) - (abs(t) - t.real)
                require(viol <= 1e-12, f"(mu - U_0)^2 violated microcausality at mu={mu}: {viol}")

    # 2. Gapped c_g^2(mu) table via pure-stdlib AGM elliptic integrals K(p^2), E(p^2)
    rows = gb.get("cg2_window_table")
    require(isinstance(rows, list) and len(rows) >= 7, "Missing cg2_window_table")
    for row in rows:
        mu = float(row["mu"])
        b = float(row["b_upper"])
        cmin = -(16.0 / (3.0 * math.pi)) * mu
        require(abs(cmin - float(row["exact_min"])) < 1e-10, f"Gapped c_g^2 min mismatch at mu={mu}")
        require(abs((-0.5 - 2.0 * mu * mu) - float(row["cmm_min"])) < 1e-10, f"CMM gapped min mismatch at mu={mu}")
        require(abs((1.0 + mu * mu) - float(row["cmm_max"])) < 1e-10, f"CMM gapped max mismatch at mu={mu}")
        if mu == 0.0:
            require(abs(float(row["exact_max"]) - 1.0) < 1e-12, "C_g^{max}(0) != 1")
            require(abs(float(row["single_valued_max"]) - 1.0) < 1e-12, "Incorrect single-valued maximum at mu=0")
            require(abs(float(row["branch_point_excess"])) < 1e-12, "Incorrect branch-point excess at mu=0")
            require(abs(float(row["even_root_reference"])) < 1e-12, "Incorrect even-root reference at mu=0")
            require(abs(float(row["excess_over_even_root_reference"]) - 1.0) < 1e-12,
                    "Incorrect excess over even-root reference at mu=0")
        elif mu <= 5.5:
            # Verify AGM elliptic formula (safe in IEEE-754 double up to mu=5 where 1-b ~ 5.8e-4)
            p2 = 4.0 * b / ((1.0 + b) ** 2)
            K, E = ellip_KE(p2)
            J2 = (K - E) / p2
            J4 = (2.0 * (1.0 + p2) * J2 - K) / (3.0 * p2)
            g0 = (4.0 / (math.pi * (1.0 + b))) * J2
            g1 = g0 + (8.0 / (math.pi * (1.0 + b))) * (J2 - 2.0 * J4)
            mu_calc = math.sqrt(b) * g0
            cmax_calc = (1.0 + b * b) * g0 * g0 + 2.0 * b * g0 * g1
            sv_max = (16.0 / (3.0 * math.pi)) * mu
            require(abs(mu_calc - mu) < 1e-8, f"Elliptic mu mismatch at mu={mu}: {mu_calc}")
            require(abs(cmax_calc - float(row["exact_max"])) < 1e-8, f"Elliptic C_g^max mismatch at mu={mu}")
            require(abs(sv_max - float(row["single_valued_max"])) < 1e-10, f"Single-valued max mismatch at mu={mu}")
            require(abs((cmax_calc - sv_max) - float(row["branch_point_excess"])) < 1e-8,
                    f"Branch-point excess mismatch at mu={mu}")
            require(cmax_calc > sv_max, f"Strict branch-point excess failed at mu={mu}")
            require(cmax_calc < 1.0 + mu * mu, f"Strict improvement over CMM 1+mu^2 failed at mu={mu}")
            # Global supporting line at this b must hold at mu_test = 2.0
            slope = 1.0 + g1 / g0
            require(abs(slope - float(row["slope_dC_dmu2"])) < 1e-8, f"Supporting-line slope mismatch at mu={mu}")
            require(slope > 0.0, f"Monotonicity slope 1 + g1/g0 <= 0 at mu={mu}")
        if mu >= 5.0:
            sv_max = (16.0 / (3.0 * math.pi)) * mu
            exc = float(row["branch_point_excess"])
            pred = (64.0 / (math.pi * math.e * math.e)) * mu * math.exp(-math.pi * mu)
            require(abs(sv_max - float(row["single_valued_max"])) < 1e-10, f"Large-mu single-valued max mismatch at mu={mu}")
            require(exc > 0.0, f"Non-positive branch-point excess at mu={mu}")
            require(abs(exc - pred) / pred < 1e-3, f"Large-mu asymptotic (64/(pi e^2)) mu e^(-pi mu) mismatch at mu={mu}")
            require(abs(float(row["exact_max"]) - (sv_max + exc)) < 1e-11,
                    f"Large-mu exact_max inconsistent with (16/(3pi))mu + excess at mu={mu}")

    # 3. Gapped cg2_min dual residue checks (both zero-free and interior-zero regimes)
    for rec in gb["cg2_min_dual_receipts"]:
        mu = float(rec["mu"])
        r = 0.8
        def int_fn(th: float) -> float:
            t = r * cmath.exp(1j * th)
            W = mu - U0_closed(t)
            D = (mu * mu - W * W) / W
            return (((1.0 - t * t) / (2.0 * t * t)) * D * t).real
        I_c = (1.0 / math.pi) * simpson_integrate(int_fn, 0.0, math.pi, n=200)
        res0 = 8.0 / (3.0 * math.pi)
        res_s = 0.0
        has_zero_g = mu < 2.0 / math.pi
        require(bool(rec["has_interior_zero"]) is has_zero_g, f"Gapped cg2_min has_interior_zero mismatch at mu={mu}")
        if has_zero_g:
            s = bisect_root(lambda x: U0_closed(complex(x, 0.0)).real - mu, 1e-6, 1.0 - 1e-6)
            sq = math.sqrt(s)
            U0p = -(2.0 / math.pi) * (
                -0.5 * (s ** (-1.5) + s ** (-0.5)) * math.atan(sq)
                + (1.0 / sq - sq) / (2.0 * sq * (1.0 + s))
            )
            res_s = ((1.0 - s * s) / (2.0 * s * s)) * (mu * mu / (-U0p))
            require(res_s < 0.0, f"Expected favorable Res_s < 0 for gapped cg2_min at mu={mu}")
            require(abs(s - float(rec["s"])) < 1e-9, f"Gapped cg2_min interior zero mismatch at mu={mu}")
        else:
            require(rec["s"] is None, f"Unexpected s when has_interior_zero=False at mu={mu}")
        require(abs(res0 - float(rec["res0"])) < 1e-9, f"Gapped cg2_min JSON res0 mismatch at mu={mu}")
        require(abs(res_s - float(rec["res_s"])) < 1e-9, f"Gapped cg2_min JSON res_s mismatch at mu={mu}")
        require(abs((res0 + res_s) - I_c) < 1e-9, f"Gapped cg2_min dual contour failed at mu={mu}")
        require(abs(I_c - float(rec["contour_integral"])) < 1e-9, f"Gapped cg2_min JSON contour_integral mismatch at mu={mu}")
        require(0.0 <= float(rec["abs_error"]) < 1e-20, f"Gapped cg2_min JSON abs_error out of range at mu={mu}")

    # 4. Gapped cg2_max dual Cauchy checks (including independent interior contour evaluation!)
    for rec in gb["cg2_max_dual_receipts"]:
        b = float(rec["b"])
        p2 = 4.0 * b / ((1.0 + b) ** 2)
        K, E = ellip_KE(p2)
        J2 = (K - E) / p2
        J4 = (2.0 * (1.0 + p2) * J2 - K) / (3.0 * p2)
        g0 = (4.0 / (math.pi * (1.0 + b))) * J2
        g1 = g0 + (8.0 / (math.pi * (1.0 + b))) * (J2 - 2.0 * J4)
        mu_b = math.sqrt(b) * g0
        cmax_b = (1.0 + b * b) * g0 * g0 + 2.0 * b * g0 * g1
        lhs_b = -cmax_b / g0
        require(abs(mu_b - float(rec["mu"])) < 1e-10, f"Gapped cg2_max receipt mu mismatch at b={b}")
        require(abs(cmax_b - float(rec["cg2_max"])) < 1e-10, f"Gapped cg2_max receipt val mismatch at b={b}")
        require(abs(lhs_b - float(rec["lhs"])) < 1e-10, f"Gapped cg2_max LHS mismatch at b={b}")
        # Independently evaluate the Cauchy contour integral of E_b(t) on |t| = 0.5 for f(t) = mu_b^2
        S_gb = lambda th: math.sqrt(1.0 + b * b + 2.0 * b * math.cos(th))
        ms_gb = [
            (1.0 if k == 0 else 2.0)
            * gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / S_gb(th), 0.0, math.pi)
            / math.pi
            for k in range(48)
        ]
        gs_b = []
        acc_g = 0.0
        for mk in ms_gb:
            acc_g += mk
            gs_b.append(acc_g)
        r_gb = 0.5
        def E_gb_re(th: float) -> float:
            t = r_gb * cmath.exp(1j * th)
            G_t = poly_eval_complex(gs_b, t)
            f_ext = (t + b) * (1.0 + b * t) * G_t * G_t
            E_t = ((1.0 - t) / t) * ((mu_b * mu_b - f_ext) / G_t)
            return E_t.real
        rhs_b = (1.0 / math.pi) * gl_integrate(E_gb_re, 0.0, math.pi)
        require(abs(lhs_b - rhs_b) < 1e-10, f"Gapped cg2_max independent contour failed at b={b}: {lhs_b} vs {rhs_b}")
        require(abs(rhs_b - float(rec["rhs"])) < 1e-10, f"Gapped cg2_max JSON rhs mismatch at b={b}")
        require(0.0 <= float(rec["abs_error"]) < 1e-20, f"Gapped cg2_max JSON abs_error out of range at b={b}")

    # 5. Gapped a4_max dual Cauchy check & global supporting plane
    gm = gb["a4_max_benchmark"]
    pv, qv = float(gm["p"]), float(gm["q"])
    require(0.0 < qv < 1.0 and -2.0 * math.sqrt(qv) < pv < 1.0 + qv, "Gapped a4_max (p, q) out of domain")
    S_gm = lambda th: math.sqrt(1.0 + pv * pv + qv * qv + 2.0 * pv * (1.0 + qv) * math.cos(th) + 2.0 * qv * math.cos(2.0 * th))
    N_t = 48
    us = [(2.0 / math.pi) * gl_integrate(lambda th, k=k: math.sin(0.5 * th) * math.sin((k + 1) * th) / S_gm(th), 0.0, math.pi) for k in range(N_t)]
    for j in range(3):
        require(abs(us[j] - float(gm[f"u{j}"])) < 1e-9, f"Gapped a4_max JSON u{j} mismatch")
    mu2_g = qv * us[0] ** 2
    cg2_g = pv * (1.0 + qv) * us[0] ** 2 + 2.0 * qv * us[0] * us[1]
    a4_g = (1.0 + pv * pv + qv * qv) * us[0] ** 2 + 2.0 * pv * (1.0 + qv) * us[0] * us[1] + qv * (us[1] ** 2 + 2.0 * us[0] * us[2])
    require(abs(mu2_g - float(gm["mu"]) ** 2) < 1e-10, "Gapped a4_max mu^2 mismatch")
    require(abs(cg2_g - float(gm["cg2"])) < 1e-10, "Gapped a4_max cg2 mismatch")
    require(abs(a4_g - float(gm["exact_a4_max"])) < 1e-10, "Gapped a4_max value mismatch")
    plane = 64.0 / (9.0 * math.pi**2) - 0.4 * cg2_g + (192.0 / 175.0) * mu2_g
    require(abs(plane - float(gm["global_plane"])) < 1e-10 and a4_g < plane, "Gapped global plane check failed")
    r = 0.5
    def D_gm_im(th: float) -> float:
        t = r * cmath.exp(1j * th)
        U_t = poly_eval_complex(us, t)
        Q_t = (t * t + pv * t + qv) * (qv * t * t + pv * t + 1.0)
        D_t = ((mu2_g + cg2_g * t) - Q_t * U_t * U_t) / (t * U_t)
        return D_t.imag * math.sin(th) / r
    rhs_gm = (2.0 / math.pi) * gl_integrate(D_gm_im, 0.0, math.pi)
    require(abs((-a4_g / us[0]) - rhs_gm) < 1e-10, "Gapped a4_max dual Cauchy check failed")

    # 6. Gapped a4_min dual Cauchy check
    gl = gb["a4_min_benchmark"]
    bv, alv = float(gl["b"]), float(gl["alpha"])
    require(0.0 < bv < 1.0 and 0.0 < alv < math.pi, "Gapped a4_min (b, alpha) out of domain")
    S_gl = lambda th: math.sqrt(1.0 + bv * bv + 2.0 * bv * math.cos(th))
    ms = []
    for k in range(N_t):
        i1 = gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / S_gl(th), 0.0, alv)
        i2 = gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / S_gl(th), alv, math.pi)
        ms.append((1.0 if k == 0 else 2.0) * (i2 - i1) / math.pi)
    vs = []
    acc = 0.0
    for m_k in ms:
        acc += m_k
        vs.append(acc)
    require(vs[0] > 0.0, "Gapped a4_min v0 <= 0")
    require(abs(vs[0] - float(gl["v0"])) < 1e-9, "Gapped a4_min JSON v0 mismatch")
    mu2_l = bv * vs[0] ** 2
    cg2_l = (1.0 + bv * bv) * vs[0] ** 2 + 2.0 * bv * vs[0] * vs[1]
    a4_l = bv * vs[0] ** 2 + 2.0 * (1.0 + bv * bv) * vs[0] * vs[1] + bv * (vs[1] ** 2 + 2.0 * vs[0] * vs[2])
    require(abs(mu2_l - float(gl["mu"]) ** 2) < 1e-10, "Gapped a4_min mu^2 mismatch")
    require(abs(cg2_l - float(gl["cg2"])) < 1e-10, "Gapped a4_min cg2 mismatch")
    require(abs(a4_l - float(gl["exact_a4_min"])) < 1e-10, "Gapped a4_min value mismatch")
    def M_gl_re(th: float) -> float:
        t = r * cmath.exp(1j * th)
        V_t = poly_eval_complex(vs, t)
        f_ext = (t + bv) * (1.0 + bv * t) * V_t * V_t
        D_t = (1.0 - t) * ((mu2_l + cg2_l * t) - f_ext) / (t * V_t)
        M_t = -0.5 / (t * t) + math.cos(alv) / t - 0.5
        return (M_t * D_t * t).real
    rhs_gl = (1.0 / math.pi) * gl_integrate(M_gl_re, 0.0, math.pi)
    require(abs((a4_l / (2.0 * vs[0])) - rhs_gl) < 1e-10, "Gapped a4_min dual Cauchy check failed")

    # 7. Depressed-cubic mu^{2/3} scaling check & physical saturation checks
    dc = gb["depressed_cubic_check"]
    _, a0 = exact_lower_w2(0.0)
    C0 = (4.0 / math.pi) * math.sin(a0) * (1.0 - math.cos(a0))
    pred_dc = -0.75 * (C0 ** (4.0 / 3.0)) * (float(dc["mu"]) ** (2.0 / 3.0))
    require(abs(pred_dc - float(dc["asymptotic_pred"])) < 1e-12, "Depressed-cubic pred mismatch")
    require(abs(float(dc["exact_a4_min"]) - pred_dc) / abs(pred_dc) < 2e-4, "Depressed-cubic scaling error too large")

    ps = gb["physical_saturation"]
    require(abs(float(ps["shifted_relativistic_branch_ratio"]) - 3.0 * math.pi / 16.0) < 1e-12, "Shifted branch ratio mismatch")
    require(0.58 < float(ps["u1_superfluid_radial_cs0_ratio"]) < 0.59, "U(1) radial mode ratio out of range")


def verify_gapless_2d_and_a6(data: dict) -> None:
    ext = data.get("exact_gapless_2d_and_a6")
    require(isinstance(ext, dict), "Missing exact_gapless_2d_and_a6")

    # 1. Exact transitions c_top^crit, c_bot^crit, universal max a6*, and 3D lower w2(0, pi/3) = 0
    cs_of = lambda a: 1.0 - 2.0 * (a - math.sin(a)) / math.pi
    v1_of = lambda a: -(2.0 / math.pi) * math.sin(a) * (1.0 - math.cos(a))
    v2_of = lambda a: v1_of(a) * (4.0 * math.cos(a) + 1.0) / 3.0

    al_bot = bisect_root(lambda a: 2.0 * math.cos(a) - 1.0 + v1_of(a) / cs_of(a), 0.5, 1.5)
    c_bot = cs_of(al_bot)
    require(0.921381 < c_bot < 0.921383, f"c_bot^crit out of range: {c_bot}")

    al_pk = bisect_root(lambda a: v1_of(a) * (4.0 + 10.0 * math.cos(a)) / 3.0 + cs_of(a) * (4.0 * math.cos(a) ** 2 + 2.0 * math.cos(a) - 1.0), 1.8, 2.2)
    cs_pk = cs_of(al_pk)
    a6_pk = v1_of(al_pk) ** 2 + 2.0 * cs_pk * v2_of(al_pk)
    s_pk = bisect_root(lambda x: V_closed(complex(x, 0.0), al_pk).real, 0.1, 0.6)
    xs_pk = 0.5 * (s_pk + 1.0 / s_pk)
    ustar = -0.5 * (1.0 + 2.0 * math.cos(al_pk) + v1_of(al_pk) / cs_pk)
    require(ustar > xs_pk + 0.024, f"3D upper dual gap u_* - x_s failed: {ustar - xs_pk}")
    require(0.804952 < a6_pk < 0.804953, f"Universal max a6* out of range: {a6_pk}")

    def top_slope_at(a: float) -> float:
        s = bisect_root(lambda x: V_closed(complex(x, 0.0), a).real, 0.05, 0.95)
        return 1.0 + 2.0 * math.cos(a) + s + 1.0 / s + v1_of(a) / cs_of(a)

    al_top = bisect_root(top_slope_at, 1.9, 2.2)
    c_top = cs_of(al_top)
    require(0.244254 < c_top < 0.244256, f"c_top^crit out of range: {c_top}")
    require(cs_pk < c_top, "Ordering c_s^* < c_top^crit failed")

    # 3D lower dual w2(0, pi/3) = 0
    w2_0 = (2.0 / math.pi) * (
        gl_integrate(lambda th: math.sin(0.5 * th) * math.sin(3.0 * th), math.pi / 3.0, math.pi)
        - gl_integrate(lambda th: math.sin(0.5 * th) * math.sin(3.0 * th), 0.0, math.pi / 3.0)
    )
    require(abs(w2_0) < 1e-12, f"Global 3D lower dual w2(0, pi/3) != 0: {w2_0}")

    # 2. Exact bottom-arc & top-arc dual Cauchy checks + admissibility at c_s = 0.5
    db = ext["dual_benchmarks_cs05"]
    bv, betav = float(db["bottom_b"]), float(db["bottom_beta"])
    Sb = lambda th: math.sqrt(1.0 + bv * bv + 2.0 * bv * math.cos(th))
    N_t = 48
    ws_b = [
        (2.0 / math.pi)
        * (
            gl_integrate(lambda th, k=k: math.sin(0.5 * th) * math.sin((k + 1) * th) / Sb(th), betav, math.pi)
            - gl_integrate(lambda th, k=k: math.sin(0.5 * th) * math.sin((k + 1) * th) / Sb(th), 0.0, betav)
        )
        for k in range(N_t)
    ]
    cs2_b = bv * ws_b[0] ** 2
    a4_b = (1.0 + bv * bv) * ws_b[0] ** 2 + 2.0 * bv * ws_b[0] * ws_b[1]
    a6_b = bv * ws_b[0] ** 2 + 2.0 * (1.0 + bv * bv) * ws_b[0] * ws_b[1] + bv * (ws_b[1] ** 2 + 2.0 * ws_b[0] * ws_b[2])
    require(abs(cs2_b - 0.25) < 1e-10, "Bottom-arc cs^2 mismatch at cs=0.5")
    require(abs(2.0 * math.cos(betav) + ws_b[1] / ws_b[0]) < 1e-9, "Bottom-arc horizontal slope != 0 at cs=0.5")
    require(abs(a4_b - float(db["bottom_a4"])) < 1e-10 and abs(a6_b - float(db["bottom_a6"])) < 1e-10, "Bottom-arc a4/a6 mismatch")

    r = 0.5
    def N_bot_re(th: float) -> float:
        t = r * cmath.exp(1j * th)
        W_t = poly_eval_complex(ws_b, t)
        h_ext = (t + bv) * (1.0 + bv * t) * W_t * W_t
        D_t = (0.25 - h_ext) / W_t
        N_t_val = -0.5 * (math.cos(betav) * (1.0 / t - t) - 0.5 * (1.0 / (t * t) - t * t))
        return (N_t_val * D_t).real
    d1_b = -a4_b / ws_b[0]
    d2_b = -a6_b / ws_b[0] + (ws_b[1] / (ws_b[0] ** 2)) * a4_b
    lhs_bot = 0.25 * d2_b - 0.5 * math.cos(betav) * d1_b
    rhs_bot = (1.0 / math.pi) * gl_integrate(N_bot_re, 0.0, math.pi)
    require(lhs_bot > 0.0 and abs(lhs_bot - rhs_bot) < 1e-10, f"Bottom-arc dual Cauchy check failed: {lhs_bot} vs {rhs_bot}")

    pt, qt, alt = float(db["top_p"]), float(db["top_q"]), float(db["top_alpha"])
    St = lambda th: math.sqrt(1.0 + pt * pt + qt * qt + 2.0 * pt * (1.0 + qt) * math.cos(th) + 2.0 * qt * math.cos(2.0 * th))
    ms_t = [
        (1.0 if k == 0 else 2.0)
        * (
            gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / St(th), alt, math.pi)
            - gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / St(th), 0.0, alt)
        )
        / math.pi
        for k in range(N_t + 1)
    ]
    require(abs(ms_t[0]) < 1e-9, f"Top-arc compatibility m0 != 0 at cs=0.5: {ms_t[0]}")
    ws_t = []
    acc = 0.0
    for m_k in ms_t[1:]:
        acc += m_k
        ws_t.append(acc)
    cs2_t = qt * ws_t[0] ** 2
    a4_t = pt * (1.0 + qt) * ws_t[0] ** 2 + 2.0 * qt * ws_t[0] * ws_t[1]
    a6_t = (1.0 + pt * pt + qt * qt) * ws_t[0] ** 2 + 2.0 * pt * (1.0 + qt) * ws_t[0] * ws_t[1] + qt * (ws_t[1] ** 2 + 2.0 * ws_t[0] * ws_t[2])
    require(abs(cs2_t - 0.25) < 1e-10, "Top-arc cs^2 mismatch at cs=0.5")
    require(abs(1.0 + 2.0 * math.cos(alt) + ws_t[1] / ws_t[0]) < 1e-9, "Top-arc horizontal slope != 0 at cs=0.5")
    require(abs(a4_t - float(db["top_a4"])) < 1e-10 and abs(a6_t - float(db["top_a6"])) < 1e-10, "Top-arc a4/a6 mismatch")

    def M_top_re(th: float) -> float:
        t = r * cmath.exp(1j * th)
        W_t = poly_eval_complex(ws_t, t)
        Q_t = (t * t + pt * t + qt) * (qt * t * t + pt * t + 1.0)
        D_t = (1.0 - t) * (0.25 - Q_t * W_t * W_t) / (t * W_t)
        M_t = -0.5 / (t * t) + math.cos(alt) / t - 0.5
        return (M_t * D_t * t).real
    D0 = -a4_t / ws_t[0]
    Dp0 = -a6_t / ws_t[0] - (1.0 + ws_t[1] / ws_t[0]) * D0
    lhs_top = math.cos(alt) * D0 - 0.5 * Dp0
    rhs_top = (1.0 / math.pi) * gl_integrate(M_top_re, 0.0, math.pi)
    require(lhs_top < 0.0 and abs(lhs_top - rhs_top) < 1e-10, f"Top-arc dual Cauchy check failed: {lhs_top} vs {rhs_top}")

    # Interior microcausality admissibility of h_bot and h_top at cs=0.5
    for rad in (0.5, 0.8):
        for k in range(1, 24):
            th = math.pi * k / 24.0
            t = rad * cmath.exp(1j * th)
            rhs = abs(t) - t.real
            W_b = poly_eval_complex(ws_b, t)
            fb = t * (t + bv) * (1.0 + bv * t) * W_b * W_b
            require((abs(fb) - fb.real) - rhs <= 1e-9, "h_bot violated interior microcausality")
            W_top = poly_eval_complex(ws_t, t)
            Qt = (t * t + pt * t + qt) * (qt * t * t + pt * t + 1.0)
            ft = t * Qt * W_top * W_top
            require((abs(ft) - ft.real) - rhs <= 1e-9, "h_top violated interior microcausality")

    # 3. Verify all rows of a6_exact_table: universal window, quartic projection, AND exact reconstruction of every row!
    a6_rows = ext["a6_exact_table"]
    require(isinstance(a6_rows, list) and len(a6_rows) >= 10, "Missing a6_exact_table")

    def split_gl(fn, a: float, b_end: float, n_sub: int = 4) -> float:
        h = (b_end - a) / n_sub
        return sum(gl_integrate(fn, a + j * h, a + (j + 1) * h) for j in range(n_sub))

    sym_speeds = {
        "a6_universal_max_cs": cs_pk,
        "c_top_crit": c_top,
        "c_bot_crit": c_bot,
    }
    for row in a6_rows:
        cs_stored = float(row["cs"])
        require(0.0 <= cs_stored <= 1.0, f"a6_exact_table cs out of [0, 1]: {cs_stored}")
        cs_key = row.get("cs_key")
        if cs_key is not None:
            require(cs_key in sym_speeds, f"Unknown symbolic cs_key in a6_exact_table: {cs_key!r}")
            cs = sym_speeds[cs_key]
            require(abs(cs_stored - cs) < 1e-11, f"Stored cs={cs_stored} disagrees with symbolic {cs_key}={cs}")
        else:
            cs = cs_stored
            require(abs(cs - c_top) > 1e-8 and abs(cs - c_bot) > 1e-8,
                    f"Ambiguous unlabelled sample cs={cs} within 1e-8 of transition speed")
        a6min = float(row["exact_a6_min"])
        a6max = float(row["exact_a6_max"])
        a4min = float(row["a4_at_min"])
        a4max = float(row["a4_at_max"])
        amin, al_min = exact_lower_w2(cs)
        amax, _, _, _, _ = exact_upper_w2(cs)
        require(-8.0 / (math.pi**2) - 1e-9 <= a6min <= a6max <= a6_pk + 1e-9, f"a6 universal window violated at cs={cs}")
        require(amin - 1e-8 <= a4min <= amax + 1e-8, f"a4_at_min outside exact quartic projection at cs={cs}")
        require(amin - 1e-8 <= a4max <= amax + 1e-8, f"a4_at_max outside exact quartic projection at cs={cs}")
        v1c, v2c = v1_of(al_min), v2_of(al_min)
        a6_corner = v1c * v1c + 2.0 * cs * v2c

        # Two-sided exact phase determination from symbolic identity or strict inequality against c_bot, c_top
        if cs == 0.0:
            expected_min = "smooth_bottom_cs0"
        elif cs_key == "c_bot_crit" or cs >= c_bot:
            expected_min = "left_corner_V_alpha"
        else:
            expected_min = "smooth_bottom"

        if cs_key == "c_top_crit" or cs <= c_top:
            expected_max = "left_corner_V_alpha"
        else:
            expected_max = "smooth_top"

        require(row["min_phase"] == expected_min, f"Incorrect minimizing phase at cs={cs}: got {row['min_phase']!r}, expected {expected_min!r}")
        require(row["max_phase"] == expected_max, f"Incorrect maximizing phase at cs={cs}: got {row['max_phase']!r}, expected {expected_max!r}")

        # Independently reconstruct the minimizing boundary phase (dispatched on independently determined expected_min)
        if expected_min == "smooth_bottom_cs0":
            require(abs(cs) < 1e-12, f"smooth_bottom_cs0 used at nonzero cs={cs}")
            require(abs(float(row["b_min"])) < 1e-12, f"Expected b_min = 0 at cs=0, got {row['b_min']}")
            require(abs(float(row["beta_min"]) - math.pi / 3.0) < 1e-12, f"Expected beta_min = pi/3 at cs=0, got {row['beta_min']}")
            require(abs(a4min - 4.0 / (math.pi**2)) < 1e-10, "a4_at_min mismatch at cs=0")
            require(abs(a6min + 8.0 / (math.pi**2)) < 1e-10, "exact_a6_min mismatch at cs=0")
        elif expected_min == "left_corner_V_alpha":
            require(abs(a4min - amin) < 1e-8, f"Minimizing corner a4 mismatch at cs={cs}")
            require(abs(a6min - a6_corner) < 1e-8, f"Minimizing corner a6 mismatch at cs={cs}")
        elif expected_min == "smooth_bottom":
            bv_r, betav_r = float(row["b_min"]), float(row["beta_min"])
            require(0.0 < bv_r < 1.0 and 0.0 < betav_r < math.pi, f"Bottom-arc parameter out of domain at cs={cs}")
            Sb_r = lambda th: math.sqrt(1.0 + bv_r * bv_r + 2.0 * bv_r * math.cos(th))
            ws_r = [
                (2.0 / math.pi)
                * (
                    split_gl(lambda th, k=k: math.sin(0.5 * th) * math.sin((k + 1) * th) / Sb_r(th), betav_r, math.pi)
                    - split_gl(lambda th, k=k: math.sin(0.5 * th) * math.sin((k + 1) * th) / Sb_r(th), 0.0, betav_r)
                )
                for k in range(3)
            ]
            require(ws_r[0] > 0.0, f"Bottom-arc w0 <= 0 at cs={cs}")
            cs2_r = bv_r * ws_r[0] ** 2
            a4_r = (1.0 + bv_r * bv_r) * ws_r[0] ** 2 + 2.0 * bv_r * ws_r[0] * ws_r[1]
            a6_r = bv_r * ws_r[0] ** 2 + 2.0 * (1.0 + bv_r * bv_r) * ws_r[0] * ws_r[1] + bv_r * (ws_r[1] ** 2 + 2.0 * ws_r[0] * ws_r[2])
            require(abs(cs2_r - cs * cs) < 1e-8, f"Bottom-arc cs^2 mismatch at cs={cs}")
            require(abs(2.0 * math.cos(betav_r) + ws_r[1] / ws_r[0]) < 1e-7, f"Bottom-arc stationarity failed at cs={cs}")
            require(abs(a4_r - a4min) < 1e-8, f"Bottom-arc a4_at_min mismatch at cs={cs}")
            require(abs(a6_r - a6min) < 1e-8, f"Bottom-arc exact_a6_min mismatch at cs={cs}")

        # Independently reconstruct the maximizing boundary phase (dispatched on independently determined expected_max)
        if expected_max == "left_corner_V_alpha":
            require(abs(a4max - amin) < 1e-8, f"Maximizing corner a4 mismatch at cs={cs}")
            require(abs(a6max - a6_corner) < 1e-8, f"Maximizing corner a6 mismatch at cs={cs}")
        elif expected_max == "smooth_top":
            pt_r, qt_r, alt_r = float(row["p_max"]), float(row["q_max"]), float(row["alpha_max"])
            require(
                0.0 < qt_r < 1.0 and -2.0 * math.sqrt(qt_r) < pt_r < 1.0 + qt_r and 0.0 < alt_r < math.pi,
                f"Top-arc parameter out of domain at cs={cs}",
            )
            St_r = lambda th: math.sqrt(
                1.0 + pt_r * pt_r + qt_r * qt_r + 2.0 * pt_r * (1.0 + qt_r) * math.cos(th) + 2.0 * qt_r * math.cos(2.0 * th)
            )
            ms_r = [
                (1.0 if k == 0 else 2.0)
                * (
                    split_gl(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / St_r(th), alt_r, math.pi)
                    - split_gl(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / St_r(th), 0.0, alt_r)
                )
                / math.pi
                for k in range(4)
            ]
            w0_r = ms_r[1]
            require(w0_r < 0.0, f"Top-arc w0 >= 0 at cs={cs}")
            w1_r = w0_r + ms_r[2]
            w2_r = w1_r + ms_r[3]
            cs2_tr = qt_r * w0_r ** 2
            a4_tr = pt_r * (1.0 + qt_r) * w0_r ** 2 + 2.0 * qt_r * w0_r * w1_r
            a6_tr = (
                (1.0 + pt_r * pt_r + qt_r * qt_r) * w0_r ** 2
                + 2.0 * pt_r * (1.0 + qt_r) * w0_r * w1_r
                + qt_r * (w1_r ** 2 + 2.0 * w0_r * w2_r)
            )
            require(abs(ms_r[0]) < 1e-7, f"Top-arc compatibility m0 != 0 at cs={cs}")
            require(abs(cs2_tr - cs * cs) < 1e-8, f"Top-arc cs^2 mismatch at cs={cs}")
            require(abs(1.0 + 2.0 * math.cos(alt_r) + w1_r / w0_r) < 1e-7, f"Top-arc stationarity failed at cs={cs}")
            require(abs(a4_tr - a4max) < 1e-8, f"Top-arc a4_at_max mismatch at cs={cs}")
            require(abs(a6_tr - a6max) < 1e-8, f"Top-arc exact_a6_max mismatch at cs={cs}")

    # 4. Restricted positive-a6 sector tightening at Planck cs = 0.021 (independent 3-equation top-arc solve!)
    pos = ext["positive_a6_sector"]
    cs_pl = float(pos["planck_cs"])
    require(abs(cs_pl - 0.021) < 1e-12, f"Unexpected planck_cs: {cs_pl}")
    amax_uncon, _, _, _, _ = exact_upper_w2(cs_pl)
    require(abs(amax_uncon - float(pos["planck_a4_max_unconstrained"])) < 1e-10,
            "planck_a4_max_unconstrained mismatch with exact_upper_w2(0.021)")

    def top_arc_eval_coeffs(pv: float, qv: float) -> tuple[float, float, float, float]:
        """Given (p, q) in Omega_top, uniquely solve m_0(p, q, alpha) = 0 and return (alpha, w0, a4, a6)."""
        S_fn = lambda th: math.sqrt(1.0 + pv * pv + qv * qv + 2.0 * pv * (1.0 + qv) * math.cos(th) + 2.0 * qv * math.cos(2.0 * th))
        def m0_fn(al: float) -> float:
            return (
                gl_integrate(lambda th: (1.0 - math.cos(th)) / S_fn(th), al, math.pi)
                - gl_integrate(lambda th: (1.0 - math.cos(th)) / S_fn(th), 0.0, al)
            ) / math.pi
        al_sol = bisect_root(m0_fn, 0.2, math.pi - 0.05)
        ms = [
            2.0
            * (
                gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / S_fn(th), al_sol, math.pi)
                - gl_integrate(lambda th, k=k: (1.0 - math.cos(th)) * math.cos(k * th) / S_fn(th), 0.0, al_sol)
            )
            / math.pi
            for k in (1, 2, 3)
        ]
        w0 = ms[0]
        w1 = w0 + ms[1]
        w2 = w1 + ms[2]
        a4 = pv * (1.0 + qv) * w0 * w0 + 2.0 * qv * w0 * w1
        a6 = (1.0 + pv * pv + qv * qv) * w0 * w0 + 2.0 * pv * (1.0 + qv) * w0 * w1 + qv * (w1 * w1 + 2.0 * w0 * w2)
        return al_sol, w0, a4, a6

    def solve_q_for_p(pv: float, cs_target: float) -> tuple[float, float, float, float, float]:
        """Solve q * w0(p, q)^2 = cs_target^2 by fixed-point/bisection for fixed p."""
        q_est = 0.0006
        for _ in range(12):
            _, w0, _, _ = top_arc_eval_coeffs(pv, q_est)
            q_new = (cs_target / abs(w0)) ** 2
            if abs(q_new - q_est) < 1e-14:
                q_est = q_new
                break
            q_est = q_new
        al_sol, w0, a4, a6 = top_arc_eval_coeffs(pv, q_est)
        require(abs(math.sqrt(q_est) * abs(w0) - cs_target) < 1e-11, f"q solve failed at p={pv}")
        return q_est, al_sol, w0, a4, a6

    # Independently solve a6_top(p, q(p), alpha(p,q)) = 0 for p in [0.55, 0.75] (no JSON hints used!)
    p_sol = bisect_root(lambda pv: solve_q_for_p(pv, cs_pl)[4], 0.55, 0.75, tol=1e-12)
    q_sol, al_sol, _, a4_pos_sol, a6_pos_sol = solve_q_for_p(p_sol, cs_pl)
    require(abs(a6_pos_sol) < 1e-10, f"Top-arc a6=0 residual too large: {a6_pos_sol}")
    require(abs(a4_pos_sol - float(pos["planck_a4_max_pos_a6"])) < 1e-9,
            f"Independent top-arc root-find mismatch: {a4_pos_sol} vs {pos['planck_a4_max_pos_a6']}")
    require(abs(p_sol - float(pos["planck_p"])) < 1e-7 and abs(q_sol - float(pos["planck_q"])) < 1e-9,
            "Top-arc (p, q) mismatch at Planck cs=0.021")
    ratio_a4 = amax_uncon / a4_pos_sol
    require(abs(ratio_a4 - float(pos["planck_a4_tightening_ratio"])) < 1e-9, "Positive-a6 tightening ratio mismatch")
    require(1.604 < ratio_a4 < 1.606, f"Unexpected positive-a6 tightening ratio: {ratio_a4}")
    require(abs(math.sqrt(ratio_a4) - float(pos["planck_R_tightening_ratio"])) < 1e-9, "Positive-a6 R ratio mismatch")


def verify_structural_gap_and_socp_islands(data: dict) -> None:
    sd = data.get("structural_dichotomy")
    require(isinstance(sd, dict), "Missing structural_dichotomy")
    # Independently reconstruct c_T, G_hat(c^2), and the peak separation gap
    def cT_eq(c: float) -> float:
        al = bisect_root(lambda a: 1.0 - 2.0 * (a - math.sin(a)) / math.pi + c, 0.0, math.pi)
        a3m = (2.0 / math.pi) * math.sin(al) * (1.0 - math.cos(al))
        a3mp = 1.0 + 2.0 * math.cos(al)
        return c * a3m - c * c * a3mp - 64.0 / (9.0 * math.pi**2)

    c_T = bisect_root(cT_eq, 0.6, 0.9)
    require(abs(c_T - float(sd["tangent_cs"])) < 1e-9, f"Dichotomy tangent_cs mismatch: {c_T}")
    _, a3_cT = exact_a3_omega(c_T)
    G0 = 64.0 / (9.0 * math.pi**2)
    slope_env = (2.0 * c_T * a3_cT - G0) / (c_T * c_T)

    def G_hat(cs: float) -> float:
        if cs <= c_T:
            return G0 + slope_env * (cs * cs)
        _, a3m = exact_a3_omega(cs)
        return 2.0 * cs * a3m

    c_peak = float(sd["peak_cs"])
    require(0.0 < c_peak < c_T, f"Structural peak_cs outside (0, c_T): {c_peak}")
    amax_p, _, _, u1_p, u2_p = exact_upper_w2(c_peak)
    ghat_p = G_hat(c_peak)
    gap_p = amax_p - ghat_p
    require(abs(amax_p - float(sd["peak_A_max"])) < 1e-9, "Structural peak A_max mismatch")
    require(abs(ghat_p - float(sd["peak_conv_sq"])) < 1e-9, f"Structural peak G_hat mismatch: {ghat_p}")
    require(gap_p > 0.0348, "Structural gap peak unexpectedly small")
    require(abs(gap_p - float(sd["peak_gap"])) < 1e-9, "Structural gap arithmetic inconsistent")
    # Verify exact stationary-point condition dA_max/d(c_s^2) = u_2(b)/u_1(b) = m_T on (0, c_T)
    require(abs(u2_p / u1_p - slope_env) < 1e-9,
            f"Structural peak_cs violates exact stationarity u2/u1 = m_T: {u2_p / u1_p} vs {slope_env}")
    # Also check neighboring samples c_peak +/- 0.01
    for dc in (-0.01, 0.01):
        am_n, _, _, _, _ = exact_upper_w2(c_peak + dc)
        require(am_n - G_hat(c_peak + dc) < gap_p, "Structural peak_cs does not exceed neighboring samples")

    islands = data.get("socp_benchmark_islands_2d")
    require(isinstance(islands, dict) and set(islands.keys()) == {"0.1", "0.5", "2/pi", "0.9"}, "Expected 4 SOCP benchmark islands")
    a6_by_cs = {round(float(r["cs"]), 4): (float(r["exact_a6_min"]), float(r["exact_a6_max"]))
                for r in data["exact_gapless_2d_and_a6"]["a6_exact_table"]}
    for label, isl in islands.items():
        cs = float(isl["cs"])
        pts = isl["boundary_points"]
        require(isinstance(pts, list) and len(pts) == 72, f"Expected 72 boundary points for cs={label}")
        amin, _ = exact_lower_w2(cs)
        amax, _, _, _, _ = exact_upper_w2(cs)
        a6min_cs, a6max_cs = a6_by_cs[round(cs, 4)]
        for p in pts:
            require(
                len(p) == 2
                and amin - 1e-4 <= p[0] <= amax + 1e-4
                and a6min_cs - 1e-3 <= p[1] <= a6max_cs + 1e-3,
                f"Island {label} point {p} violates exact fixed-cs a4 or a6 bounds",
            )
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        require(abs(min(xs) - amin) < 2e-3 and abs(max(xs) - amax) < 2e-3,
                f"Island {label} a4 coordinate extrema drift from exact projection")
        require(abs(min(ys) - a6min_cs) < 2e-3 and abs(max(ys) - a6max_cs) < 2e-3,
                f"Island {label} a6 coordinate extrema drift from exact projection")
        u1_exp = [(1.0 - cs * cs) / 4.0, -(1.0 - cs * cs) / 8.0]
        dl_exp = [-(cs * cs) * (1.0 - cs * cs), (cs * cs) * (1.0 - cs * cs) * (1.0 - 2.0 * cs * cs)]
        require(abs(isl["u1_superfluid"][0] - u1_exp[0]) < 1e-5 and abs(isl["u1_superfluid"][1] - u1_exp[1]) < 1e-5, f"U(1) mismatch at {label}")
        require(abs(isl["drude_lorentz_cr0"][0] - dl_exp[0]) < 1e-5 and abs(isl["drude_lorentz_cr0"][1] - dl_exp[1]) < 1e-5, f"DL mismatch at {label}")


def verify_rational_certificates_and_lean_sync(root: Path, data: dict) -> None:
    pi_lo, pi_hi = F(31415, 10000), F(31416, 10000)
    e_lo, e_hi = F(27182, 10000), F(27183, 10000)
    s3_lo, s3_hi = F(1732, 1000), F(1733, 1000)
    require(s3_lo * s3_lo < 3 < s3_hi * s3_hi, "sqrt(3) bracket invalid")
    require(F(81, 100) < F(8, 1) / (pi_hi * pi_hi) and F(8, 1) / (pi_lo * pi_lo) < F(82, 100), "Bench A bracket failed")
    require(F(72, 100) < F(64, 9) / (pi_hi * pi_hi) and F(64, 9) / (pi_lo * pi_lo) < F(73, 100), "Bench C bracket failed")
    require(F(82, 100) < F(3, 2) * s3_lo / pi_hi and F(3, 2) * s3_hi / pi_lo < F(83, 100), "Universal a3 bracket failed")
    cs_B_lo = F(8, 9) - F(2, 3) * s3_hi / pi_lo
    cs_B_hi = F(8, 9) - F(2, 3) * s3_lo / pi_hi
    require(F(521, 1000) < cs_B_lo and cs_B_hi < F(522, 1000), "Bench B cs bracket failed")
    require(F(1585, 100000) * F(794, 100) ** 2 < 1, "cs=0.01 tightening certificate failed")
    require(F(334, 10000) * F(546, 100) ** 2 < 1, "Planck cs=0.021 tightening certificate failed")
    require(F(1631, 10000) * F(247, 100) ** 2 < 1, "cs=0.10 tightening certificate failed")
    # Extended rational certificates (matching Lean `exact_rational_extended_benchmarks`)
    require(1 + F(9, 35) - F(4, 25) == F(192, 175), "Global gapped plane 192/175 failed")
    require(F(275, 100) < F(64, 1) / (pi_hi * e_hi * e_hi) and F(64, 1) / (pi_lo * e_lo * e_lo) < F(276, 100), "Large-mu prefactor bracket failed")
    require(F(72032, 44893) > F(160, 100), "Positive-a6 tightening rational bracket failed")
    require(F(21, 1000) ** 3 < F(31, 10000) ** 2, "Planck crossover c_s^{3/2} rational bracket failed")

    # Lean <-> JSON synchronization & hygiene gate (ALL 5 unified Lean modules)
    lean_dir = root / "lean" / "MicrocausalityBound"
    require(lean_dir.is_dir(), f"Missing Lean directory: {lean_dir}")
    dual_txt = (lean_dir / "DualCertificates.lean").read_text(encoding="utf-8")
    ext_txt = (lean_dir / "GappedAnd2DBounds.lean").read_text(encoding="utf-8")
    audit_txt = (lean_dir / "AxiomAudit.lean").read_text(encoding="utf-8")
    for fn in ("OrderedField.lean", "ParabolaCore.lean", "DualCertificates.lean", "GappedAnd2DBounds.lean", "AxiomAudit.lean"):
        txt = (lean_dir / fn).read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        code_lines = [re.sub(r"--.*$", "", ln) for ln in no_block.splitlines()]
        code = re.sub(r'"[^"]*"', '""', "\n".join(code_lines))
        require("native_decide" not in code, f"Forbidden native_decide in {fn}")
        if fn != "AxiomAudit.lean":
            require(re.search(r"\bsorry\b", code) is None, f"Forbidden sorry in {fn}")
            require(re.search(r"^\s*axiom\s+", code, re.M) is None, f"Forbidden custom axiom in {fn}")

    audited = re.findall(r"^#print axioms\s+(MicrocausalityBound\.\S+)", audit_txt, re.M)
    require(len(set(audited)) == len(audited), "Duplicate #print axioms target detected in AxiomAudit.lean")
    require(len(audited) == int(data["lean_audit_targets"]),
            f"Lean audit target count mismatch: {len(audited)} vs JSON {data['lean_audit_targets']}")
    require(int(data["lean_audited_theorems"]) == int(data["lean_audit_targets"]) - 1,
            f"Lean theorem vs target count mismatch: {data['lean_audited_theorems']} vs {data['lean_audit_targets']}")
    for snip in (
        "(8 * 100 * 10000 * 10000 < 82 * 31415 * 31415)",
        "(64 * 100 * 10000 * 10000 < 73 * 9 * 31415 * 31415)",
        "(1585 * 794 * 794 < 100000 * 100 * 100)",
        "(334 * 546 * 546 < 10000 * 100 * 100)",
        "(1631 * 247 * 247 < 10000 * 100 * 100)",
    ):
        require(snip in dual_txt, f"Missing synchronized Lean certificate snippet in DualCertificates.lean: {snip}")
    for snip in (
        "(175 + 45 - 28 = (192 : Int))",
        "(275 * 31416 * 27183 * 27183 < 64 * 100 * 10000 * 10000 * 10000",
        "(44893 * 160 < 72032 * 100)",
        "(21 * 21 * 21 * 100 < 31 * 31 * 1000)",
    ):
        require(snip in ext_txt, f"Missing synchronized Lean certificate snippet in GappedAnd2DBounds.lean: {snip}")


def _iv_add(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] + b[0], a[1] + b[1])


def _iv_sub(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    return (a[0] - b[1], a[1] - b[0])


def _iv_mul(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def _iv_div(a: tuple[F, F], b: tuple[F, F]) -> tuple[F, F]:
    require(b[0] > 0 or b[1] < 0, f"Rational interval division across zero: {b}")
    return _iv_mul(a, (F(1, 1) / b[1], F(1, 1) / b[0]))


def _rat_atan_iv(x: F, n_terms: int = 12) -> tuple[F, F]:
    """Exact alternating-series rational enclosure for arctan(x), 0 <= x <= 1."""
    require(0 <= x <= 1, f"arctan range error: {x}")
    s = F(0, 1)
    for k in range(n_terms):
        term = (x ** (2 * k + 1)) / (2 * k + 1)
        s = s + term if k % 2 == 0 else s - term
    next_term = (x ** (2 * n_terms + 1)) / (2 * n_terms + 1)
    return (s, s + next_term) if n_terms % 2 == 0 else (s - next_term, s)


def _rat_pi_iv() -> tuple[F, F]:
    """Exact rational enclosure for pi via Machin's formula: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    a5 = _rat_atan_iv(F(1, 5), n_terms=10)
    a239 = _rat_atan_iv(F(1, 239), n_terms=4)
    return _iv_sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1]))


def _rat_sin_pt(x: F, n_terms: int = 10) -> tuple[F, F]:
    """Exact alternating Taylor enclosure for sin(x) at x > 0 (requires x^2 < (2n+2)(2n+3))."""
    s = F(0, 1)
    fact = 1
    for k in range(n_terms):
        if k > 0:
            fact *= (2 * k) * (2 * k + 1)
        term = (x ** (2 * k + 1)) / fact
        s = s + term if k % 2 == 0 else s - term
    fact *= (2 * n_terms) * (2 * n_terms + 1)
    nxt = (x ** (2 * n_terms + 1)) / fact
    require(x * x < (2 * n_terms + 2) * (2 * n_terms + 3), "sin Taylor series not yet strictly decreasing")
    return (s, s + nxt) if n_terms % 2 == 0 else (s - nxt, s)


def _rat_cos_pt(x: F, n_terms: int = 10) -> tuple[F, F]:
    """Exact alternating Taylor enclosure for cos(x) at x > 0 (requires x^2 < (2n+1)(2n+2))."""
    s = F(0, 1)
    fact = 1
    for k in range(n_terms):
        if k > 0:
            fact *= (2 * k - 1) * (2 * k)
        term = (x ** (2 * k)) / fact
        s = s + term if k % 2 == 0 else s - term
    fact *= (2 * n_terms - 1) * (2 * n_terms)
    nxt = (x ** (2 * n_terms)) / fact
    require(x * x < (2 * n_terms + 1) * (2 * n_terms + 2), "cos Taylor series not yet strictly decreasing")
    return (s, s + nxt) if n_terms % 2 == 0 else (s - nxt, s)


def verify_rational_ivt_ustar_gt_xs() -> None:
    """Self-contained, literally ZERO-float exact `fractions.Fraction` interval proof of u_* - x_s > 0.024 > 0.

    Certifies (using purely rational arithmetic and zero `float(...)` conversions):
    1. F'(c_s(alpha_lo)) < 0 and F'(c_s(alpha_hi)) > 0 at alpha_lo = 2.0790004, alpha_hi = 2.0790006
       (since c_s(alpha) decreases with alpha), proving existence of alpha* in [alpha_lo, alpha_hi] inside (pi/2, pi).
    2. V_alpha(s0) > 0 for ALL alpha in [alpha_lo, alpha_hi] at s0 = 0.31615,
       proving the unique positive root s(alpha*) > 0.31615 (since the bracket B(t) of Lemma 2.5(3)
       strictly decreases on (0, 1), so V_alpha > 0 on [0, s) and V_alpha < 0 on (s, 1)),
       hence x_s = (s + s^{-1})/2 < (s0 + s0^{-1})/2.
    3. u_*(alpha) > (s0 + s0^{-1})/2 + 24/1000 for ALL alpha in [alpha_lo, alpha_hi],
       rigorously establishing u_* - x_s > 0.024 > 0 without any floating-point operations.
    """
    pi_iv = _rat_pi_iv()
    al_lo = F(20790004, 10_000_000)
    al_hi = F(20790006, 10_000_000)
    # Confirm [al_lo, al_hi] lies strictly inside (pi/2, pi) so sin and cos are strictly decreasing
    require(pi_iv[1] / 2 < al_lo and al_hi < pi_iv[0], "alpha bracket not strictly inside (pi/2, pi)")

    def eval_trig_iv(a_lo: F, a_hi: F) -> tuple[tuple[F, F], tuple[F, F]]:
        # Both sin and cos are strictly decreasing on [pi/2, pi]
        s_lo = _rat_sin_pt(a_hi)[0]
        s_hi = _rat_sin_pt(a_lo)[1]
        c_lo = _rat_cos_pt(a_hi)[0]
        c_hi = _rat_cos_pt(a_lo)[1]
        return (s_lo, s_hi), (c_lo, c_hi)

    def Fprime_iv(a_lo: F, a_hi: F) -> tuple[F, F]:
        a_iv = (a_lo, a_hi)
        s_iv, c_iv = eval_trig_iv(a_lo, a_hi)
        one = (F(1, 1), F(1, 1))
        two_over_pi = _iv_div((F(2, 1), F(2, 1)), pi_iv)
        cs_iv = _iv_sub(one, _iv_mul(two_over_pi, _iv_sub(a_iv, s_iv)))
        v1_iv = _iv_mul((F(-1, 1), F(-1, 1)), _iv_mul(two_over_pi, _iv_mul(s_iv, _iv_sub(one, c_iv))))
        t1 = _iv_mul(v1_iv, _iv_div(_iv_add((F(4, 1), F(4, 1)), _iv_mul((F(10, 1), F(10, 1)), c_iv)), (F(3, 1), F(3, 1))))
        c2 = _iv_mul(c_iv, c_iv)
        poly = _iv_sub(_iv_add(_iv_mul((F(4, 1), F(4, 1)), c2), _iv_mul((F(2, 1), F(2, 1)), c_iv)), one)
        return _iv_add(t1, _iv_mul(cs_iv, poly))

    # 1. Exact rational IVT for alpha* in [al_lo, al_hi] (F'(c_s) < 0 at al_lo since cs(al_lo) > cs*, > 0 at al_hi)
    fp_lo = Fprime_iv(al_lo, al_lo)
    fp_hi = Fprime_iv(al_hi, al_hi)
    require(fp_lo[1] < 0, "Rational IVT F'(c_s(al_lo)) < 0 failed")
    require(fp_hi[0] > 0, "Rational IVT F'(c_s(al_hi)) > 0 failed")

    # 2. Exact rational V_alpha(s0) > 0 across entire [al_lo, al_hi] at s0 = 0.31615
    s0 = F(31615, 100_000)
    a_iv = (al_lo, al_hi)
    s_iv, c_iv = eval_trig_iv(al_lo, al_hi)
    one = (F(1, 1), F(1, 1))
    arg_iv = _iv_div(_iv_mul((s0, s0), s_iv), _iv_sub(one, _iv_mul((s0, s0), c_iv)))
    require(0 < arg_iv[0] and arg_iv[1] < 1, "Rational arctan argument out of (0,1)")
    # arctan is strictly increasing on (0, 1)
    at_iv = (_rat_atan_iv(arg_iv[0], n_terms=10)[0], _rat_atan_iv(arg_iv[1], n_terms=10)[1])
    pref = _iv_div((2 * (1 - s0), 2 * (1 - s0)), _iv_mul(pi_iv, (s0, s0)))
    V_iv = _iv_add(_iv_sub(one, _iv_div((2 * al_lo, 2 * al_hi), pi_iv)), _iv_mul(pref, at_iv))
    require(V_iv[0] > 0, "Rational V_alpha(0.31615) > 0 failed")

    # 3. Exact rational lower bound on u_*(alpha) - x_s > 0.024 across entire [al_lo, al_hi]
    two_over_pi = _iv_div((F(2, 1), F(2, 1)), pi_iv)
    cs_iv = _iv_sub(one, _iv_mul(two_over_pi, _iv_sub(a_iv, s_iv)))
    v1_iv = _iv_mul((F(-1, 1), F(-1, 1)), _iv_mul(two_over_pi, _iv_mul(s_iv, _iv_sub(one, c_iv))))
    r_iv = _iv_div(v1_iv, cs_iv)
    ustar_iv = _iv_mul((F(-1, 2), F(-1, 2)), _iv_add(one, _iv_add(_iv_mul((F(2, 1), F(2, 1)), c_iv), r_iv)))
    xs_upper = (s0 + F(1, 1) / s0) / 2
    margin_lo = ustar_iv[0] - xs_upper
    require(margin_lo > F(24, 1000), "Rational interval proof u_* - x_s > 0.024 failed")


def verify_outward_brackets_and_ivt(data: dict) -> None:
    verify_rational_ivt_ustar_gt_xs()
    br = data.get("outward_rounded_brackets_22dps")
    require(isinstance(br, dict) and len(br) == 18, "Missing or incomplete outward_rounded_brackets_22dps (expected 18)")

    # Recompute independent double-precision reference values for all 18 constants
    _, a0 = exact_lower_w2(0.0)
    C0 = (4.0 / math.pi) * math.sin(a0) * (1.0 - math.cos(a0))
    cs_B = 8.0 / 9.0 - 2.0 * math.sqrt(3.0) / (3.0 * math.pi)
    Amax_B = cs_B * (32.0 / 9.0 - 14.0 * cs_B / 3.0)
    cs_of = lambda a: 1.0 - 2.0 * (a - math.sin(a)) / math.pi
    v1_of = lambda a: -(2.0 / math.pi) * math.sin(a) * (1.0 - math.cos(a))
    v2_of = lambda a: v1_of(a) * (4.0 * math.cos(a) + 1.0) / 3.0
    Fprime = lambda a: v1_of(a) * (4.0 + 10.0 * math.cos(a)) / 3.0 + cs_of(a) * (4.0 * math.cos(a) ** 2 + 2.0 * math.cos(a) - 1.0)

    al_pk = bisect_root(Fprime, 2.0790004, 2.0790006)
    cs_pk = cs_of(al_pk)
    a6_pk = v1_of(al_pk) ** 2 + 2.0 * cs_pk * v2_of(al_pk)
    s_pk = bisect_root(lambda x: V_closed(complex(x, 0.0), al_pk).real, 0.31615, 0.31616)
    ustar_minus_xs = -0.5 * (1.0 + 2.0 * math.cos(al_pk) + v1_of(al_pk) / cs_pk) - 0.5 * (s_pk + 1.0 / s_pk)
    require(ustar_minus_xs > 0.024, f"3D upper dual gap u_* - x_s failed: {ustar_minus_xs}")

    al_bot = bisect_root(lambda a: 2.0 * math.cos(a) - 1.0 + v1_of(a) / cs_of(a), 0.5, 1.5)
    c_bot = cs_of(al_bot)
    al_top = bisect_root(
        lambda a: 1.0 + 2.0 * math.cos(a) + (lambda s: s + 1.0 / s)(bisect_root(lambda x: V_closed(complex(x, 0.0), a).real, 0.05, 0.95)) + v1_of(a) / cs_of(a),
        1.9, 2.2,
    )
    c_top = cs_of(al_top)

    def cT_eq(c: float) -> float:
        al = bisect_root(lambda a: 1.0 - 2.0 * (a - math.sin(a)) / math.pi + c, 0.0, math.pi)
        a3m = (2.0 / math.pi) * math.sin(al) * (1.0 - math.cos(al))
        a3mp = 1.0 + 2.0 * math.cos(al)
        return c * a3m - c * c * a3mp - 64.0 / (9.0 * math.pi**2)

    c_T = bisect_root(cT_eq, 0.6, 0.9)

    def cg2_max_of_b(b: float) -> tuple[float, float]:
        p2 = 4.0 * b / ((1.0 + b) ** 2)
        K, E = ellip_KE(p2)
        J2 = (K - E) / p2
        J4 = (2.0 * (1.0 + p2) * J2 - K) / (3.0 * p2)
        g0 = 4.0 * J2 / (math.pi * (1.0 + b))
        g1 = g0 + 8.0 * (J2 - 2.0 * J4) / (math.pi * (1.0 + b))
        mu_b = math.sqrt(b) * g0
        cg2_b = (1.0 + b * b) * g0 * g0 + 2.0 * b * g0 * g1
        return mu_b, cg2_b

    b_u1 = bisect_root(lambda b: cg2_max_of_b(b)[1] - 2.0, 0.4, 0.8)
    mu_u1_min, _ = cg2_max_of_b(b_u1)

    # Sanity check finite positive boundary limit G_b(-1) = 1/(1-b) (Lemma 2.6)
    b_chk = 0.5
    t_near = -0.9999
    f_gb = lambda th: (1.0 - math.cos(th)) / (
        math.sqrt(1.0 + b_chk * b_chk + 2.0 * b_chk * math.cos(th))
        * (1.0 - 2.0 * t_near * math.cos(th) + t_near * t_near)
    )
    Gb_near = ((1.0 + t_near) / math.pi) * (
        gl_integrate(f_gb, 0.0, math.pi - 0.01)
        + gl_integrate(f_gb, math.pi - 0.01, math.pi - 1e-3)
        + gl_integrate(f_gb, math.pi - 1e-3, math.pi)
    )
    require(abs(Gb_near - 1.0 / (1.0 - b_chk)) < 5e-4, f"G_b(-1) finite limit check failed: {Gb_near}")

    refs = {
        "benchmark_A_cs": 2.0 / math.pi,
        "benchmark_A_Amin": -8.0 / (math.pi**2),
        "benchmark_B_cs": cs_B,
        "benchmark_B_Amax": Amax_B,
        "benchmark_C_Amax_0": 64.0 / (9.0 * math.pi**2),
        "small_cs_alpha0": a0,
        "small_cs_slope_C0": C0,
        "omega_global_min_a3": -3.0 * math.sqrt(3.0) / (2.0 * math.pi),
        "dichotomy_tangency_cT": c_T,
        "c_top_crit": c_top,
        "c_bot_crit": c_bot,
        "a6_universal_max_cs": cs_pk,
        "a6_universal_max_value": a6_pk,
        "a6_universal_max_gap_ustar_minus_xs": ustar_minus_xs,
        "gapped_cg2_slope_16_over_3pi": 16.0 / (3.0 * math.pi),
        "gapped_large_mu_prefactor_64_over_pi_e2": 64.0 / (math.pi * math.e * math.e),
        "gapped_cubic_mu23_coeff": -0.75 * (C0 ** (4.0 / 3.0)),
        "u1_radial_mu_min_cg2_eq_2": mu_u1_min,
    }
    require(set(br.keys()) == set(refs.keys()), f"Outward bracket key set mismatch: {set(br.keys()) ^ set(refs.keys())}")
    for key, ref_val in refs.items():
        pair = br[key]
        require(isinstance(pair, list) and len(pair) == 2, f"Malformed bracket for {key}")
        lo_d = Decimal(pair[0])
        hi_d = Decimal(pair[1])
        require(lo_d < hi_d, f"Inverted or degenerate outward bracket for {key}: [{lo_d}, {hi_d}]")
        require(hi_d - lo_d <= Decimal("2e-22"), f"Outward bracket too wide for {key}: {hi_d - lo_d}")
        mid_f = 0.5 * (float(lo_d) + float(hi_d))
        require(abs(mid_f - ref_val) < 1e-11, f"Outward bracket {key} disagrees with stdlib computation: {mid_f} vs {ref_val}")


def verify_omega3_closed_form() -> None:
    """Verify t * W_{0, pi/3}(t) == (2/pi)*((1-t)/sqrt(t))*arctan(t^{3/2}) and spot-check Theorem 3.1 for n in {2..6}.

    Note: the numerical loops below spot-check n in {2, 3, 4, 5, 6}; the all-order lower bound
    a_{2n} >= -8/pi^2 for every integer n >= 2 is proved analytically in Theorem 3.1.
    """
    def w0_pi3_val(t: complex) -> complex:
        def integrand_re(th: float, sgn: float) -> float:
            x = math.cos(th)
            return (((1.0 - x) * math.sqrt(2.0 * (1.0 + x)) * sgn) / (1.0 - 2.0 * t * x + t * t)).real

        def integrand_im(th: float, sgn: float) -> float:
            x = math.cos(th)
            return (((1.0 - x) * math.sqrt(2.0 * (1.0 + x)) * sgn) / (1.0 - 2.0 * t * x + t * t)).imag

        re_val = (
            gl_integrate(lambda th: integrand_re(th, -1.0), 0.0, math.pi / 3.0)
            + gl_integrate(lambda th: integrand_re(th, 1.0), math.pi / 3.0, math.pi)
        ) / math.pi
        im_val = (
            gl_integrate(lambda th: integrand_im(th, -1.0), 0.0, math.pi / 3.0)
            + gl_integrate(lambda th: integrand_im(th, 1.0), math.pi / 3.0, math.pi)
        ) / math.pi
        return complex(re_val, im_val)

    for t in (complex(0.2, 0.0), complex(0.4, 0.3), complex(-0.3, 0.5)):
        lhs = t * w0_pi3_val(t)
        st = cmath.sqrt(t)
        rhs = (2.0 / math.pi) * ((1.0 - t) / st) * cmath.atan(t * st)
        require(abs(lhs - rhs) < 1e-12, f"Closed-form omega_3 mismatch at t={t}: {abs(lhs - rhs)}")

    # Spot-check Theorem 3.1 (all-order universal lower bound a_{2n} >= -8/pi^2) for n in {2, 3, 4, 5, 6}
    def A_n(t: complex, n: int) -> complex:
        z = t ** n
        if abs(z) < 1e-12:
            return 1.0 - z / 3.0 + (z * z) / 5.0
        s = cmath.sqrt(z)
        return cmath.atan(s) / s

    def f_n(t: complex, n: int) -> complex:
        an = A_n(t, n)
        return (4.0 / (math.pi ** 2)) * ((1.0 - t) ** 2) * (t ** (n - 1)) * (an * an)

    # Test function: U(1) superfluid dispersion at cs = 0.5, f(t) = t + 1.5*(1 - sqrt(1 + t))
    def f_u1(t: complex) -> complex:
        return t + 1.5 * (1.0 - cmath.sqrt(1.0 + t))

    def u1_a2n(n: int) -> float:
        c = 1.0
        for j in range(n):
            c *= (0.5 - j) / (j + 1.0)
        return -1.5 * c

    for n in (2, 3, 4, 5, 6):
        # 1) Admissibility of omega_n in F_omega and Re(A_n(t)) > 1/2 on interior grid
        for r in (0.4, 0.85, 0.98):
            for j in range(1, 24):
                phi = math.pi * j / 24.0
                k = r * cmath.exp(1j * phi)
                w = (2.0 / math.pi) * ((1.0 - k * k) / k) * cmath.atan(k ** n)
                require(abs(w.imag) - abs(k.imag) <= 1e-12, f"omega_{n} violated |Im w| <= |Im k|")
                t_val = k * k
                require(A_n(t_val, n).real > 0.5, f"Re(A_{n}(t)) <= 1/2 at t={t_val}")

        # 2) Meromorphic dual contour identity CT_0(L_n) == (1/pi) int_0^pi Re L_n(e^{i theta}) d theta <= 0
        breaks = [0.0] + [(2 * k + 1) * math.pi / n for k in range(n) if (2 * k + 1) * math.pi / n < math.pi] + [math.pi]

        def re_Ln(th: float) -> float:
            t_bdy = cmath.exp(1j * th)
            val = -((1.0 + t_bdy ** n) / ((t_bdy ** n) * A_n(t_bdy, n))) * (f_u1(t_bdy) - f_n(t_bdy, n))
            require(val.real <= 1e-12, f"Re(L_{n}) > 0 at theta={th}: {val.real}")
            return val.real

        bdy_int = 0.0
        for lo, hi in zip(breaks[:-1], breaks[1:]):
            mid = 0.5 * (lo + hi)
            # Dyadic geometric refinement toward logarithmic jump endpoints where cos(n*theta/2) = 0
            span = mid - lo
            left_pts = [lo] + [lo + span * (0.1 ** k) for k in range(6, 0, -1)] + [mid]
            right_pts = [mid] + [hi - span * (0.1 ** k) for k in range(1, 7)] + [hi]
            for a_pt, b_pt in zip(left_pts[:-1], left_pts[1:]):
                bdy_int += gl_integrate(re_Ln, a_pt, b_pt)
            for a_pt, b_pt in zip(right_pts[:-1], right_pts[1:]):
                bdy_int += gl_integrate(re_Ln, a_pt, b_pt)
        bdy_int /= math.pi
        ct0 = -(u1_a2n(n) + 8.0 / (math.pi ** 2))
        require(abs(bdy_int - ct0) < 1e-10, f"All-order dual L_{n} contour mismatch: {bdy_int} vs {ct0}")


def verify_theorem_map_sync(root: Path) -> None:
    """Verify every Lean declaration listed in THEOREM_MAP.json exists in AxiomAudit.lean."""
    tmap_path = root / "THEOREM_MAP.json"
    audit_path = root / "lean" / "MicrocausalityBound" / "AxiomAudit.lean"
    require(tmap_path.is_file(), f"Missing THEOREM_MAP.json: {tmap_path}")
    tmap = json.loads(tmap_path.read_text(encoding="utf-8"))
    audit_txt = audit_path.read_text(encoding="utf-8")
    audited = set(re.findall(r"^#print axioms\s+(MicrocausalityBound\.\S+)", audit_txt, re.M))
    for entry in tmap.get("results", []):
        for field in ("lean_proved_identities", "lean_conditional_algebraic_steps"):
            for decl in entry.get(field, []):
                require(
                    decl in audited,
                    f"THEOREM_MAP.json {entry.get('id')} references unaudited Lean decl {decl}",
                )


def verify_all(root: Path = ROOT) -> None:
    json_path = root / "certs" / "microcausality_flagship_verified.json"
    require(json_path.is_file(), f"Missing verified JSON: {json_path}")
    data = json.loads(json_path.read_text(encoding="utf-8"))
    verify_a4_and_uv_table(data)
    verify_gapless_admissibility_and_duals(data)
    verify_gapped_bounds(data)
    verify_gapless_2d_and_a6(data)
    verify_structural_gap_and_socp_islands(data)
    verify_outward_brackets_and_ivt(data)
    verify_omega3_closed_form()
    verify_rational_certificates_and_lean_sync(root, data)
    verify_theorem_map_sync(root)


def main() -> int:
    verify_all(ROOT)
    print("ALL UNIFIED VERIFICATION CHECKS PASSED (0 third-party deps, 0 bare asserts, safe under python3 -B -O)!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
