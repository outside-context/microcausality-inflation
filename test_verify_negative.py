#!/usr/bin/env python3
"""45-case negative-control perturbation suite for `verify.py` (safe under `python3 -B -O`).

Confirms that `verify.py` rejects 45 concrete perturbations—each asserting the
specific expected diagnostic message—covering schema integrity, gapless/gapped
envelopes, dual contour identities and all archived dual operands (including
analytic V'(s) at 1e-9 and gapped quartic moments u0..u2, v0), endpoint
parities, two-sided phase selection and full 2D a6 table reconstruction, exact
peak stationarity, fixed-cs SOCP coordinate extrema, outward-rounded Arb
brackets, JSON <-> Lean sync, and THEOREM_MAP.json <-> AxiomAudit.lean sync.
"""
from __future__ import annotations

import copy
import json
import math
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify  # noqa: E402


def expect_fail(label: str, expected_substr: str, fn) -> None:
    try:
        fn()
    except RuntimeError as exc:
        msg = str(exc)
        if expected_substr not in msg:
            raise SystemExit(
                f"CRITICAL: negative test `{label}` failed with unexpected error {msg!r} "
                f"(expected substring {expected_substr!r})!"
            )
        print(f"  [REJECT OK] {label} -> {msg}")
        return
    raise SystemExit(f"CRITICAL: negative test `{label}` unexpectedly PASSED!")


def main() -> int:
    orig = json.loads((ROOT / "certs" / "microcausality_flagship_verified.json").read_text(encoding="utf-8"))
    print("Running 45 negative-control perturbation tests on verify.py (with specific error checks)...")

    # 1. Wrong schema string
    d = copy.deepcopy(orig)
    d["schema"] = "wrong/v0"
    expect_fail("01_wrong_schema", "Unexpected schema", lambda: verify.verify_a4_and_uv_table(d))

    # 2. Perturbed exact_min at Planck c_s = 0.021
    d = copy.deepcopy(orig)
    for row in d["a4_and_uv_table"]:
        if row["label"] == "0.021":
            row["exact_min"] += 0.001
    expect_fail("02_perturbed_planck_Amin", "exact_min mismatch at cs=0.021", lambda: verify.verify_a4_and_uv_table(d))

    # 3. Perturbed exact_max at Benchmark B
    d = copy.deepcopy(orig)
    for row in d["a4_and_uv_table"]:
        if row["label"] == "bench_B":
            row["exact_max"] -= 0.0005
    expect_fail("03_perturbed_benchB_Amax", "exact_max mismatch at cs=0.521336291941", lambda: verify.verify_a4_and_uv_table(d))

    # 4. Perturbed Kepler angle alpha
    d = copy.deepcopy(orig)
    d["a4_and_uv_table"][5]["alpha"] += 1e-4
    expect_fail("04_perturbed_alpha", "alpha mismatch at cs=0.25", lambda: verify.verify_a4_and_uv_table(d))

    # 5. Perturbed UV tightening ratio
    d = copy.deepcopy(orig)
    for row in d["a4_and_uv_table"]:
        if row["label"] == "0.01":
            row["tightening_neg"] = 9.0
    expect_fail("05_inflated_uv_tightening", "tightening_neg mismatch at cs=0.01", lambda: verify.verify_a4_and_uv_table(d))

    # 6. Perturbed SOCP convergence beyond tolerance
    d = copy.deepcopy(orig)
    d["a4_and_uv_table"][4]["socp_min"] -= 0.05
    expect_fail("06_socp_drift", "SOCP min drift at cs=0.1", lambda: verify.verify_a4_and_uv_table(d))

    # 7. Flipped has_interior_zero flag at c_s = 0.30 (< 2/pi)
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][0]["has_interior_zero"] = False
    expect_fail("07_flipped_interior_zero_flag", "has_interior_zero mismatch at cs=0.3", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 8. Tampered interior zero location s at c_s = 0.50
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][1]["s"] += 0.01
    expect_fail("08_tampered_interior_zero_s", "Interior zero s mismatch at cs=0.5", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 9. Tampered lower dual boundary integral I_bdy
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][2]["I_bdy"] += 0.001
    expect_fail("09_tampered_lower_dual_Ibdy", "Lower dual JSON I_bdy mismatch at cs=0.75", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 10. Tampered upper dual Cauchy LHS
    d = copy.deepcopy(orig)
    d["upper_dual_receipts"][1]["lhs_minus_Amax_over_u1"] -= 0.001
    expect_fail("10_tampered_upper_dual_lhs", "Upper dual LHS mismatch at cs=0.521336291941", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 11. Inflated structural dichotomy gap arithmetic inconsistency
    d = copy.deepcopy(orig)
    d["structural_dichotomy"]["peak_gap"] += 0.01
    expect_fail("11_inconsistent_structural_gap", "Structural gap arithmetic inconsistent", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 12. 2D SOCP island point violating exact A_max(c_s)
    d = copy.deepcopy(orig)
    d["socp_benchmark_islands_2d"]["0.5"]["boundary_points"][0][0] = 0.99
    expect_fail("12_island_point_exceeds_Amax", "violates exact fixed-cs a4 or a6 bounds", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 13. Corrupted U(1) superfluid benchmark point in 2D island
    d = copy.deepcopy(orig)
    d["socp_benchmark_islands_2d"]["0.9"]["u1_superfluid"][0] += 0.05
    expect_fail("13_corrupted_u1_benchmark", "U(1) mismatch at 0.9", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 14. Tampered gapped C_g^max(mu) at mu = 1.0
    d = copy.deepcopy(orig)
    for row in d["exact_gapped_bounds"]["cg2_window_table"]:
        if abs(row["mu"] - 1.0) < 1e-9:
            row["exact_max"] += 0.01
    expect_fail("14_tampered_gapped_Cg_max", "Elliptic C_g^max mismatch at mu=1.0", lambda: verify.verify_gapped_bounds(d))

    # 15. Tampered non-perturbative large-mu branch-point excess at mu = 10.0
    d = copy.deepcopy(orig)
    for row in d["exact_gapped_bounds"]["cg2_window_table"]:
        if abs(row["mu"] - 10.0) < 1e-9:
            row["branch_point_excess"] = 0.0
    expect_fail("15_zeroed_large_mu_branch_point_excess", "Non-positive branch-point excess at mu=10.0", lambda: verify.verify_gapped_bounds(d))

    # 16. Tampered gapped a4_max global supporting plane
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["a4_max_benchmark"]["global_plane"] -= 0.05
    expect_fail("16_tampered_gapped_global_plane", "Gapped global plane check failed", lambda: verify.verify_gapped_bounds(d))

    # 17. Tampered depressed-cubic mu^{2/3} scaling check
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["depressed_cubic_check"]["exact_a4_min"] *= 1.05
    expect_fail("17_tampered_depressed_cubic_scaling", "Depressed-cubic scaling error too large", lambda: verify.verify_gapped_bounds(d))

    # 18. Tampered gapless 2D bottom-arc a6_min at c_s = 0.5
    d = copy.deepcopy(orig)
    d["exact_gapless_2d_and_a6"]["dual_benchmarks_cs05"]["bottom_a6"] -= 0.01
    expect_fail("18_tampered_2d_bottom_arc_a6", "Bottom-arc a4/a6 mismatch", lambda: verify.verify_gapless_2d_and_a6(d))

    # 19. Violated universal 3D a6 window in exact table
    d = copy.deepcopy(orig)
    d["exact_gapless_2d_and_a6"]["a6_exact_table"][4]["exact_a6_max"] = 0.85
    expect_fail("19_violated_3d_universal_a6_window", "a6 universal window violated at cs=0.232630819188", lambda: verify.verify_gapless_2d_and_a6(d))

    # 20. Tampered positive-a6 tightening ratio at c_s = 0.021
    d = copy.deepcopy(orig)
    d["exact_gapless_2d_and_a6"]["positive_a6_sector"]["planck_a4_tightening_ratio"] = 2.0
    expect_fail("20_tampered_pos_a6_tightening", "Positive-a6 tightening ratio mismatch", lambda: verify.verify_gapless_2d_and_a6(d))

    # 21. Lean audit target count desync
    d = copy.deepcopy(orig)
    d["lean_audit_targets"] = 38
    expect_fail("21_lean_audit_target_count_desync", "Lean audit target count mismatch", lambda: verify.verify_rational_certificates_and_lean_sync(ROOT, d))

    # 22. Lean extended certificate literal desync (perturbing 192/175 in GappedAnd2DBounds.lean)
    def test_lean_ext_desync() -> None:
        with tempfile.TemporaryDirectory() as td:
            troot = Path(td)
            (troot / "lean" / "MicrocausalityBound").mkdir(parents=True)
            for fn in ("OrderedField.lean", "ParabolaCore.lean", "DualCertificates.lean", "GappedAnd2DBounds.lean", "AxiomAudit.lean"):
                txt = (ROOT / "lean" / "MicrocausalityBound" / fn).read_text(encoding="utf-8")
                if fn == "GappedAnd2DBounds.lean":
                    txt = txt.replace("(175 + 45 - 28 = (192 : Int))", "(175 + 45 - 28 = (191 : Int))", 1)
                (troot / "lean" / "MicrocausalityBound" / fn).write_text(txt, encoding="utf-8")
            verify.verify_rational_certificates_and_lean_sync(troot, orig)

    expect_fail("22_lean_gapped_plane_cert_desync", "Missing synchronized Lean certificate snippet in GappedAnd2DBounds.lean", test_lean_ext_desync)

    # 23. Inverted outward-rounded Arb bracket for u_* - x_s
    d = copy.deepcopy(orig)
    lo, hi = d["outward_rounded_brackets_22dps"]["a6_universal_max_gap_ustar_minus_xs"]
    d["outward_rounded_brackets_22dps"]["a6_universal_max_gap_ustar_minus_xs"] = [hi, lo]
    expect_fail("23_inverted_outward_arb_bracket", "Inverted or degenerate outward bracket for a6_universal_max_gap_ustar_minus_xs", lambda: verify.verify_outward_brackets_and_ivt(d))

    # 24. Corrupted U(1) radial minimum gap bracket mu_min(cg2=2)
    d = copy.deepcopy(orig)
    d["outward_rounded_brackets_22dps"]["u1_radial_mu_min_cg2_eq_2"] = [
        "1.1215747700000000000000",
        "1.1215747700000000000001",
    ]
    expect_fail("24_corrupted_u1_radial_mu_min_bracket", "Outward bracket u1_radial_mu_min_cg2_eq_2 disagrees with stdlib computation", lambda: verify.verify_outward_brackets_and_ivt(d))

    # 25. Over-wide non-tight outward bracket for c_top_crit
    d = copy.deepcopy(orig)
    d["outward_rounded_brackets_22dps"]["c_top_crit"] = [
        "0.2442550836398051907600",
        "0.2442550836398051907700",
    ]
    expect_fail("25_overwide_outward_arb_bracket", "Outward bracket too wide for c_top_crit", lambda: verify.verify_outward_brackets_and_ivt(d))

    # 26. Coherent tampering of positive-a6 ceiling AND both ratios (caught by independent top-arc root-solve!)
    d = copy.deepcopy(orig)
    pos = d["exact_gapless_2d_and_a6"]["positive_a6_sector"]
    pos["planck_a4_max_pos_a6"] = 0.450000
    r_fake = pos["planck_a4_max_unconstrained"] / pos["planck_a4_max_pos_a6"]
    pos["planck_a4_tightening_ratio"] = r_fake
    pos["planck_R_tightening_ratio"] = r_fake ** 0.5
    expect_fail("26_coherent_pos_a6_tampering", "Independent top-arc root-find mismatch", lambda: verify.verify_gapless_2d_and_a6(d))

    # 27. Negative stored abs_error in lower dual receipt
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][0]["abs_error"] = -1e-40
    expect_fail("27_negative_stored_abs_error", "Lower dual JSON abs_error out of range at cs=0.3", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 28. Corrupted gapped cg2_max dual contour rhs (caught by independent contour evaluation!)
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["cg2_max_dual_receipts"][0]["rhs"] += 0.01
    expect_fail("28_corrupted_gapped_cg2_max_contour_rhs", "Gapped cg2_max JSON rhs mismatch at b=0.2", lambda: verify.verify_gapped_bounds(d))

    # 29. Corrupted structural dichotomy tangent_cs (caught by independent c_T root solve!)
    d = copy.deepcopy(orig)
    d["structural_dichotomy"]["tangent_cs"] += 0.005
    expect_fail("29_corrupted_dichotomy_tangent_cs", "Dichotomy tangent_cs mismatch", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 30. Duplicate #print axioms target preserving total count
    def test_duplicate_axiom_target() -> None:
        with tempfile.TemporaryDirectory() as td:
            troot = Path(td)
            (troot / "lean" / "MicrocausalityBound").mkdir(parents=True)
            for fn in ("OrderedField.lean", "ParabolaCore.lean", "DualCertificates.lean", "GappedAnd2DBounds.lean", "AxiomAudit.lean"):
                txt = (ROOT / "lean" / "MicrocausalityBound" / fn).read_text(encoding="utf-8")
                if fn == "AxiomAudit.lean":
                    txt = txt.replace(
                        "#print axioms MicrocausalityBound.exact_rational_extended_benchmarks",
                        "#print axioms MicrocausalityBound.two_lt_add_inv",
                        1,
                    )
                (troot / "lean" / "MicrocausalityBound" / fn).write_text(txt, encoding="utf-8")
            verify.verify_rational_certificates_and_lean_sync(troot, orig)

    expect_fail("30_duplicate_print_axioms_target", "Duplicate #print axioms target detected", test_duplicate_axiom_target)

    # 31. Corrupted a6 coordinate (p[1]) of a 2D SOCP island point while preserving a4 (p[0])
    d = copy.deepcopy(orig)
    d["socp_benchmark_islands_2d"]["0.5"]["boundary_points"][0][1] = 10.0
    expect_fail("31_corrupted_2d_island_a6_coord", "violates exact fixed-cs a4 or a6 bounds", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 32. Corrupted large-mu exact_max at mu = 10.0 while preserving branch_point_excess
    d = copy.deepcopy(orig)
    for row in d["exact_gapped_bounds"]["cg2_window_table"]:
        if abs(row["mu"] - 10.0) < 1e-9:
            row["exact_max"] += 0.01
    expect_fail("32_corrupted_large_mu10_exact_max", "Large-mu exact_max inconsistent", lambda: verify.verify_gapped_bounds(d))

    # 33. Corrupted mu=0 single-valued benchmark (conflating even-root reference 0 with max_{S(0)} = 1)
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["cg2_window_table"][0]["single_valued_max"] = 0.0
    d["exact_gapped_bounds"]["cg2_window_table"][0]["branch_point_excess"] = 1.0
    expect_fail("33_corrupted_mu0_single_valued_endpoint", "Incorrect single-valued maximum at mu=0", lambda: verify.verify_gapped_bounds(d))

    # 34. Corrupted a4_at_min in a6_exact_table (quartic projection & bottom-arc reconstruction check)
    d = copy.deepcopy(orig)
    d["exact_gapless_2d_and_a6"]["a6_exact_table"][2]["a4_at_min"] = 100.0
    expect_fail("34_corrupted_a6_table_a4_at_min", "a4_at_min outside exact quartic projection at cs=0.1", lambda: verify.verify_gapless_2d_and_a6(d))

    # 35. Corrupted smooth-top exact_a6_max inside universal window (caught by full top-arc reconstruction!)
    d = copy.deepcopy(orig)
    d["exact_gapless_2d_and_a6"]["a6_exact_table"][7]["exact_a6_max"] += 1e-4
    expect_fail("35_corrupted_a6_table_smooth_top_val", "Top-arc exact_a6_max mismatch at cs=0.5", lambda: verify.verify_gapless_2d_and_a6(d))

    # 36. Coherently shifted structural peak_cs (consistent A_max/G_hat/gap, caught by exact u2/u1 = m_T stationarity!)
    d = copy.deepcopy(orig)
    sd = d["structural_dichotomy"]
    c_bad = float(sd["peak_cs"]) + 0.004
    am_bad, _, _, _, _ = verify.exact_upper_w2(c_bad)
    c_T = float(sd["tangent_cs"])
    _, a3_cT = verify.exact_a3_omega(c_T)
    G0 = 64.0 / (9.0 * 3.141592653589793 ** 2)
    m_T = (2.0 * c_T * a3_cT - G0) / (c_T * c_T)
    gh_bad = G0 + m_T * c_bad * c_bad
    sd["peak_cs"] = c_bad
    sd["peak_A_max"] = am_bad
    sd["peak_conv_sq"] = gh_bad
    sd["peak_gap"] = am_bad - gh_bad
    expect_fail("36_shifted_structural_peak_cs_stationarity", "violates exact stationarity u2/u1 = m_T", lambda: verify.verify_structural_gap_and_socp_islands(d))

    # 37. Coherent wrong-phase replacement of smooth-top max at cs=0.5 with exact left-corner V_alpha^2
    d = copy.deepcopy(orig)
    row = d["exact_gapless_2d_and_a6"]["a6_exact_table"][7]
    cs_r = float(row["cs"])
    amin_r, al_r = verify.exact_lower_w2(cs_r)
    v1_r = -(2.0 / math.pi) * math.sin(al_r) * (1.0 - math.cos(al_r))
    v2_r = v1_r * (4.0 * math.cos(al_r) + 1.0) / 3.0
    row["max_phase"] = "left_corner_V_alpha"
    row["a4_at_max"] = amin_r
    row["exact_a6_max"] = v1_r * v1_r + 2.0 * cs_r * v2_r
    row["p_max"] = None
    row["q_max"] = None
    row["alpha_max"] = None
    expect_fail("37_coherent_wrong_phase_max_a6_table", "Incorrect maximizing phase at cs=0.5", lambda: verify.verify_gapless_2d_and_a6(d))

    # 38. Coherent wrong-phase replacement of smooth-bottom min at cs=0.5 with exact left-corner V_alpha^2
    d = copy.deepcopy(orig)
    row = d["exact_gapless_2d_and_a6"]["a6_exact_table"][7]
    cs_r = float(row["cs"])
    amin_r, al_r = verify.exact_lower_w2(cs_r)
    v1_r = -(2.0 / math.pi) * math.sin(al_r) * (1.0 - math.cos(al_r))
    v2_r = v1_r * (4.0 * math.cos(al_r) + 1.0) / 3.0
    row["min_phase"] = "left_corner_V_alpha"
    row["a4_at_min"] = amin_r
    row["exact_a6_min"] = v1_r * v1_r + 2.0 * cs_r * v2_r
    row["b_min"] = 1.0
    row["beta_min"] = None
    expect_fail("38_coherent_wrong_phase_min_a6_table", "Incorrect minimizing phase at cs=0.5", lambda: verify.verify_gapless_2d_and_a6(d))

    # 39. Corrupted archived res_s operand in lower_dual_receipts
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][0]["res_s"] = 999.0
    expect_fail("39_corrupted_lower_dual_res_s", "Lower dual JSON res_s mismatch at cs=0.3", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 40. Corrupted archived cauchy_integral_r0p5 operand in upper_dual_receipts
    d = copy.deepcopy(orig)
    d["upper_dual_receipts"][1]["cauchy_integral_r0p5"] = 999.0
    expect_fail("40_corrupted_upper_dual_cauchy_integral", "Upper dual JSON cauchy_integral_r0p5 mismatch at cs=0.521336291941", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 41. Corrupted archived contour_integral operand in cg2_min_dual_receipts
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["cg2_min_dual_receipts"][0]["contour_integral"] = 999.0
    expect_fail("41_corrupted_gapped_cg2_min_contour", "Gapped cg2_min JSON contour_integral mismatch at mu=0.4", lambda: verify.verify_gapped_bounds(d))

    # 42. Small (2e-8) perturbation to archived V_prime_s (tests analytic derivative at < 1e-9!)
    d = copy.deepcopy(orig)
    d["lower_dual_receipts"][0]["V_prime_s"] += 2e-8
    expect_fail("42_perturbed_lower_dual_V_prime_s_2e8", "Lower dual JSON V_prime_s mismatch at cs=0.3", lambda: verify.verify_gapless_admissibility_and_duals(d))

    # 43. Corrupted archived u0 moment in gapped a4_max_benchmark
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["a4_max_benchmark"]["u0"] = 999.0
    expect_fail("43_corrupted_gapped_a4_max_u0", "Gapped a4_max JSON u0 mismatch", lambda: verify.verify_gapped_bounds(d))

    # 44. Corrupted archived v0 moment in gapped a4_min_benchmark
    d = copy.deepcopy(orig)
    d["exact_gapped_bounds"]["a4_min_benchmark"]["v0"] = 999.0
    expect_fail("44_corrupted_gapped_a4_min_v0", "Gapped a4_min JSON v0 mismatch", lambda: verify.verify_gapped_bounds(d))

    # 45. Stale/renamed Lean declaration in THEOREM_MAP.json (caught by verify_theorem_map_sync!)
    def test_theorem_map_desync() -> None:
        with tempfile.TemporaryDirectory() as td:
            troot = Path(td)
            (troot / "lean" / "MicrocausalityBound").mkdir(parents=True)
            (troot / "lean" / "MicrocausalityBound" / "AxiomAudit.lean").write_text(
                (ROOT / "lean" / "MicrocausalityBound" / "AxiomAudit.lean").read_text(encoding="utf-8"),
                encoding="utf-8",
            )
            tmap = json.loads((ROOT / "THEOREM_MAP.json").read_text(encoding="utf-8"))
            tmap["results"][0]["lean_proved_identities"].append("MicrocausalityBound.nonexistent_decl")
            (troot / "THEOREM_MAP.json").write_text(json.dumps(tmap), encoding="utf-8")
            verify.verify_theorem_map_sync(troot)

    expect_fail("45_theorem_map_unaudited_lean_decl", "references unaudited Lean decl", test_theorem_map_desync)

    print("\nALL 45/45 NEGATIVE-CONTROL PERTURBATION TESTS REJECTED WITH EXPECTED DIAGNOSTICS!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
