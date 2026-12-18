#!/usr/bin/env python3
"""Rigorous interval-arithmetic certification via python-flint (Arb/Acb).

Generates rigorous ball enclosures at 50-decimal-digit working precision AND
strictly outward-rounded 22-decimal-place brackets [lo, hi] (verified by directed
floor/ceiling rounding and strict Arb nesting `arb(lo) < x < arb(hi)`) for all
18 transcendental and algebraic constants reported in Appendix A (`tab:arb_constants`) of `paper/main.tex`,
together with all auxiliary certified balls stored under `arb_benchmarks`.

Uses native certified `flint.acb.elliptic_k` and `flint.acb.elliptic_e` (zero
uncertified truncation) and explicit intermediate-value-theorem (IVT) endpoint
sign-change checks in `flint.arb` for every implicit root. Note: IVT endpoint
sign changes certify root existence inside each enclosing ball; uniqueness follows
from the analytic monotonicity arguments in the paper (or, for c_{s,6}^*, from
the global 3D dual of Theorem 5.4(2)).
"""
from __future__ import annotations

import json
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR
from pathlib import Path

import flint
import mpmath as mp

flint.ctx.dps = 50
mp.mp.dps = 50

ROOT = Path(__file__).resolve().parent
JSON_PATH = ROOT / "certs" / "microcausality_flagship_verified.json"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def outward_bracket_22(x: flint.arb) -> tuple[str, str]:
    """Return 22-decimal-place strings (lo, hi) rigorously satisfying arb(lo) < x < arb(hi)."""
    lo_arb = x.lower()
    hi_arb = x.upper()
    # Extract conservative decimal bounds via 45-digit decimal formatting + directed rounding
    lo_dec = Decimal(lo_arb.str(45, radius=False))
    hi_dec = Decimal(hi_arb.str(45, radius=False))
    q = Decimal("1e-22")
    lo_r = lo_dec.quantize(q, rounding=ROUND_FLOOR)
    hi_r = hi_dec.quantize(q, rounding=ROUND_CEILING)
    lo_str = f"{lo_r:.22f}"
    hi_str = f"{hi_r:.22f}"
    # Strictly verify nesting inside Arb itself (widen by 1 ulp if boundary touches)
    if not (flint.arb(lo_str) < x and x < flint.arb(hi_str)):
        lo_r -= q
        hi_r += q
        lo_str = f"{lo_r:.22f}"
        hi_str = f"{hi_r:.22f}"
    require(flint.arb(lo_str) < x and x < flint.arb(hi_str), f"Arb nesting failed for {x}")
    return lo_str, hi_str


def arb_certify_root(label: str, fn_arb, fn_mp, guess_mp: str, radius: str = "1e-35") -> flint.arb:
    """Certify a simple root via explicit IVT opposite-sign evaluation in flint.arb."""
    r_mp = mp.findroot(fn_mp, mp.mpf(guess_mp))
    rad = flint.arb(radius)
    mid = flint.arb(mp.nstr(r_mp, 45))
    lo = mid - rad
    hi = mid + rad
    flo = fn_arb(lo)
    fhi = fn_arb(hi)
    ok = (flo < 0 and fhi > 0) or (flo > 0 and fhi < 0)
    require(bool(ok), f"IVT sign-change failed for {label}: f(lo)={flo}, f(hi)={fhi}")
    ball = mid.union(lo).union(hi)
    print(f"  [IVT OK] {label}: ball={ball} (sign change verified at +/-{radius})")
    return ball


def arb_ellip_KE_native(m: flint.arb) -> tuple[flint.arb, flint.arb]:
    """Rigorous native flint.acb complete elliptic integrals K(m), E(m) for real m in (0, 1)."""
    z = flint.acb(m)
    K_c = z.elliptic_k()
    E_c = z.elliptic_e()
    require(K_c.imag.contains(0) and E_c.imag.contains(0), "Nonzero imaginary part in real elliptic K/E")
    return K_c.real, E_c.real


def main() -> int:
    print("Running 50-digit flint.arb/acb interval certification (working precision: 50 dps)...")
    pi = flint.arb.pi()
    e = flint.arb(1).exp()
    s3 = flint.arb(3).sqrt()

    cs_A = flint.arb(2) / pi
    Amin_A = -flint.arb(8) / (pi ** 2)
    cs_B = flint.arb(8) / 9 - (flint.arb(2) * s3) / (flint.arb(3) * pi)
    Amax_B = cs_B * (flint.arb(32) / 9 - (flint.arb(14) / 3) * cs_B)
    Amax_0 = flint.arb(64) / (flint.arb(9) * pi ** 2)
    a3star = -flint.arb(3) * s3 / (flint.arb(2) * pi)
    cg_slope = flint.arb(16) / (flint.arb(3) * pi)
    excess_pref = flint.arb(64) / (pi * e * e)

    alpha0 = arb_certify_root("alpha_0", lambda a: a - a.sin() - pi / 2, lambda a: a - mp.sin(a) - mp.pi / 2, "2.30988146")
    C0 = (flint.arb(4) / pi) * alpha0.sin() * (1 - alpha0.cos())
    cubic_coeff = -(flint.arb(3) / 4) * (C0 ** (flint.arb(4) / 3))

    cs_arb = lambda a: 1 - (flint.arb(2) / pi) * (a - a.sin())
    v1_arb = lambda a: -(flint.arb(2) / pi) * a.sin() * (1 - a.cos())
    v2_arb = lambda a: v1_arb(a) * (4 * a.cos() + 1) / 3
    V_real_arb = lambda x, a: (1 - 2 * a / pi) + (2 * (1 - x) / (pi * x)) * (x * a.sin() / (1 - x * a.cos())).atan()
    cs_mp = lambda a: 1 - (2 / mp.pi) * (a - mp.sin(a))
    v1_mp = lambda a: -(2 / mp.pi) * mp.sin(a) * (1 - mp.cos(a))
    V_real_mp = lambda x, a: (1 - 2 * a / mp.pi) + (2 * (1 - x) / (mp.pi * x)) * mp.atan2(x * mp.sin(a), 1 - x * mp.cos(a))

    al_bot = arb_certify_root(
        "alpha_bot_crit",
        lambda a: 2 * a.cos() - 1 + v1_arb(a) / cs_arb(a),
        lambda a: 2 * mp.cos(a) - 1 + v1_mp(a) / cs_mp(a),
        "0.91769744",
    )
    c_bot_crit = cs_arb(al_bot)

    al_pk = arb_certify_root(
        "alpha_star_a6",
        lambda a: v1_arb(a) * (4 + 10 * a.cos()) / 3 + cs_arb(a) * (4 * a.cos() ** 2 + 2 * a.cos() - 1),
        lambda a: v1_mp(a) * (4 + 10 * mp.cos(a)) / 3 + cs_mp(a) * (4 * mp.cos(a) ** 2 + 2 * mp.cos(a) - 1),
        "2.07900048",
    )
    cs_pk = cs_arb(al_pk)
    a6_star = v1_arb(al_pk) ** 2 + 2 * cs_pk * v2_arb(al_pk)
    al_pk_mp = mp.mpf(al_pk.mid().str(48, radius=False))
    s_pk = arb_certify_root("s_star_a6", lambda x: V_real_arb(x, al_pk), lambda x: V_real_mp(x, al_pk_mp), "0.31615", radius="1e-30")
    xs_pk = (s_pk + 1 / s_pk) / 2
    ustar = -(flint.arb(1) / 2) * (1 + 2 * al_pk.cos() + v1_arb(al_pk) / cs_pk)
    ustar_minus_xs = ustar - xs_pk
    require(bool(ustar_minus_xs > flint.arb("0.024")), f"3D upper dual margin failed: {ustar_minus_xs}")

    al_top_mp, s_top_mp = mp.findroot(
        lambda a, s: (V_real_mp(s, a), 1 + 2 * mp.cos(a) + s + 1 / s + v1_mp(a) / cs_mp(a)),
        (mp.mpf("2.06667"), mp.mpf("0.33315")),
    )

    def top_slope_arb(a_val: flint.arb) -> flint.arb:
        a_mp = mp.mpf(a_val.mid().str(48, radius=False))
        s_val = arb_certify_root(
            "s_top_aux", lambda x: V_real_arb(x, a_val), lambda x: V_real_mp(x, a_mp), mp.nstr(s_top_mp, 20), radius="1e-30"
        )
        return 1 + 2 * a_val.cos() + s_val + 1 / s_val + v1_arb(a_val) / cs_arb(a_val)

    al_top_mid = flint.arb(mp.nstr(al_top_mp, 42))
    rad_top = flint.arb("1e-28")
    require(bool(top_slope_arb(al_top_mid - rad_top) * top_slope_arb(al_top_mid + rad_top) < 0), "IVT failed for alpha_top_crit")
    al_top = al_top_mid.union(al_top_mid - rad_top).union(al_top_mid + rad_top)
    c_top_crit = cs_arb(al_top)
    s_top_crit = arb_certify_root(
        "s_top_crit",
        lambda x: V_real_arb(x, al_top),
        lambda x: V_real_mp(x, al_top_mp),
        mp.nstr(s_top_mp, 20),
        radius="1e-26",
    )
    omega_min_cs = s3 / pi - flint.arb(1) / 3
    sqrt_C0 = C0.sqrt()
    a6_zero_max = (C0 * C0) / 4

    def tang_mp(c):
        ap = mp.findroot(lambda x: x - mp.sin(x) - mp.pi * (1 + c) / 2, mp.mpf("2.8"))
        return c * (2 / mp.pi) * mp.sin(ap) * (1 - mp.cos(ap)) - c * c * (1 + 2 * mp.cos(ap)) - 64 / (9 * mp.pi ** 2)

    def a3_max_arb(c: flint.arb):
        c_mp = mp.mpf(c.mid().str(48, radius=False))
        ap_mp = mp.findroot(lambda x: x - mp.sin(x) - mp.pi * (1 + c_mp) / 2, mp.mpf("2.8"))
        ap = arb_certify_root(
            "alpha_plus_aux",
            lambda x: x - x.sin() - pi * (1 + c) / 2,
            lambda x: x - mp.sin(x) - mp.pi * (1 + c_mp) / 2,
            mp.nstr(ap_mp, 20),
            radius="1e-30",
        )
        return (flint.arb(2) / pi) * ap.sin() * (1 - ap.cos()), 1 + 2 * ap.cos()

    cT_mp = mp.findroot(tang_mp, mp.mpf("0.74534"))
    cT_mid = flint.arb(mp.nstr(cT_mp, 42))
    rad_cT = flint.arb("1e-26")
    a3_lo, a3p_lo = a3_max_arb(cT_mid - rad_cT)
    a3_hi, a3p_hi = a3_max_arb(cT_mid + rad_cT)
    require(
        bool(((cT_mid - rad_cT) * a3_lo - (cT_mid - rad_cT) ** 2 * a3p_lo - Amax_0) < 0
             and ((cT_mid + rad_cT) * a3_hi - (cT_mid + rad_cT) ** 2 * a3p_hi - Amax_0) > 0),
        "IVT failed for c_T",
    )
    c_T = cT_mid.union(cT_mid - rad_cT).union(cT_mid + rad_cT)

    # Native flint.acb elliptic K, E certification of U(1) radial minimum gap mu_min(C_g^max = 2)
    def cg2_max_arb(b: flint.arb):
        p2 = 4 * b / ((1 + b) ** 2)
        K, E = arb_ellip_KE_native(p2)
        J2 = (K - E) / p2
        J4 = (2 * (1 + p2) * J2 - K) / (3 * p2)
        g0 = (4 / (pi * (1 + b))) * J2
        g1 = g0 + (8 / (pi * (1 + b))) * (J2 - 2 * J4)
        return b.sqrt() * g0, (1 + b * b) * g0 * g0 + 2 * b * g0 * g1

    def cg2_max_mp(b):
        p2 = 4 * b / (1 + b) ** 2
        K, E = mp.ellipk(p2), mp.ellipe(p2)
        J2 = (K - E) / p2
        J4 = (2 * (1 + p2) * J2 - K) / (3 * p2)
        g0 = (4 / (mp.pi * (1 + b))) * J2
        g1 = g0 + (8 / (mp.pi * (1 + b))) * (J2 - 2 * J4)
        return mp.sqrt(b) * g0, (1 + b * b) * g0 * g0 + 2 * b * g0 * g1

    b_u1 = arb_certify_root("b_u1_radial", lambda b: cg2_max_arb(b)[1] - 2, lambda b: cg2_max_mp(b)[1] - 2, "0.5922", radius="1e-30")
    mu_u1, _ = cg2_max_arb(b_u1)

    items = [
        ("benchmark_A_cs", r"Benchmark~A speed $c_{s,4}^*$", r"$2/\pi$", cs_A),
        ("benchmark_A_Amin", r"Benchmark~A global min $A_{\min}^*$", r"$-8/\pi^2$", Amin_A),
        ("benchmark_B_cs", r"Benchmark~B speed ($b=1/3$)", r"$\frac{8}{9} - \frac{2\sqrt{3}}{3\pi}$", cs_B),
        ("benchmark_B_Amax", r"Benchmark~B ceiling $A_{\max}$", r"$c_s(\frac{32}{9} - \frac{14}{3}c_s)$", Amax_B),
        ("benchmark_C_Amax_0", r"Benchmark~C ceiling $A_{\max}(0)$", r"$64/(9\pi^2)$", Amax_0),
        ("small_cs_alpha0", r"Small-$c_s$ Kepler angle $\alpha_0$", r"$\alpha_0 - \sin\alpha_0 = \pi/2$", alpha0),
        ("small_cs_slope_C0", r"Small-$c_s$ pinch slope $C_0$", r"$\frac{4}{\pi}\sin\alpha_0(1-\cos\alpha_0)$", C0),
        ("omega_global_min_a3", r"Single-valued global min $a_3^*$", r"$-3\sqrt{3}/(2\pi)$", a3star),
        ("dichotomy_tangency_cT", r"Dichotomy tangency $c_T$", r"$c_T a_3^{\max} - c_T^2(a_3^{\max})' = \frac{64}{9\pi^2}$", c_T),
        ("c_top_crit", r"Top transition $c_{\mathrm{top}}^{\mathrm{crit}}$", r"$\sigma_{\mathrm{top}}(c_{\mathrm{top}}^{\mathrm{crit}}) = 0$", c_top_crit),
        ("c_bot_crit", r"Bottom transition $c_{\mathrm{bot}}^{\mathrm{crit}}$", r"$2\cos\alpha - 1 + v_1/c_s = 0$", c_bot_crit),
        ("a6_universal_max_cs", r"Universal 3D $\ta_6$ max speed $c_{s,6}^*$", r"$F'(c_{s,6}^*) = 0$", cs_pk),
        ("a6_universal_max_value", r"Universal 3D $\ta_6$ max $\ta_6^*$", r"$v_1^2 + 2 c_{s,6}^* v_2$", a6_star),
        ("a6_universal_max_gap_ustar_minus_xs", r"3D upper dual margin $u_* - x_s$", r"$-\frac{1}{2}(1+2a+v_1/c_{s,6}^*) - \frac{s+s^{-1}}{2}$", ustar_minus_xs),
        ("gapped_cg2_slope_16_over_3pi", r"Gapped lower slope", r"$16/(3\pi)$", cg_slope),
        ("gapped_large_mu_prefactor_64_over_pi_e2", r"Large-$\mu$ branch-point prefactor", r"$64/(\pi e^2)$", excess_pref),
        ("gapped_cubic_mu23_coeff", r"Depressed-cubic $\mu^{2/3}$ coeff.", r"$-\frac{3}{4}C_0^{4/3}$", cubic_coeff),
        ("u1_radial_mu_min_cg2_eq_2", r"$U(1)$ radial threshold $\mu_{\min}(2)$", r"$C_g^{\max}(\mu_{\min}) = 2$", mu_u1),
    ]

    data = json.loads(JSON_PATH.read_text(encoding="utf-8")) if JSON_PATH.is_file() else {}
    data.pop("outward_rounded_brackets_20dps", None)
    arb_map = {
        "u1_radial_b_at_cg2_eq_2": str(b_u1),
        "alpha_top_crit": str(al_top),
        "s_top_crit": str(s_top_crit),
        "alpha_bot_crit": str(al_bot),
        "a6_universal_max_alpha": str(al_pk),
        "a6_universal_max_u_star": str(ustar),
        "a6_universal_max_x_s": str(xs_pk),
        "omega_global_min_cs": str(omega_min_cs),
        "small_cs_sqrt_C0": str(sqrt_C0),
        "a6_zero_cs_min_witness": str(Amin_A),
        "a6_zero_cs_max_witness": str(a6_zero_max),
    }
    data["arb_certification_metadata"] = {
        "working_precision_dps": 50,
        "outward_bracket_dps": 22,
        "elliptic_backend": "native flint.acb.elliptic_k and flint.acb.elliptic_e",
        "ivt_root_radii": {
            "alpha_0": "1e-35",
            "alpha_bot_crit": "1e-35",
            "alpha_star_a6": "1e-35",
            "s_star_a6": "1e-30",
            "alpha_top_crit": "1e-28",
            "s_top_crit": "1e-26",
            "dichotomy_tangency_cT": "1e-26",
            "b_u1_radial": "1e-30",
        },
    }
    brackets = {}
    print("\n--- CERTIFIED 22-DPS OUTWARD-ROUNDED LATEX ROWS (50-DPS WORKING PRECISION) ---")
    for key, label, defn, ball in items:
        arb_map[key] = str(ball)
        lo, hi = outward_bracket_22(ball)
        brackets[key] = [lo, hi]
        print(f"  [BALL] {key} = {ball}")
        print(f"  [TEX ] {label} & {defn} & $[{lo},\\; {hi}]$ \\\\")
    data["arb_benchmarks"] = arb_map
    data["outward_rounded_brackets_22dps"] = brackets
    JSON_PATH.parent.mkdir(parents=True, exist_ok=True)
    JSON_PATH.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL 18 FLINT.ARB/ACB BALLS (29 ARCHIVED ARB KEYS) & 22-DPS OUTWARD BRACKETS CERTIFIED AND SAVED TO {JSON_PATH.name}!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
