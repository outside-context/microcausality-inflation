import Lean
import MicrocausalityBound.OrderedField
import MicrocausalityBound.ParabolaCore
import MicrocausalityBound.DualCertificates
import MicrocausalityBound.GappedAnd2DBounds

/-!
# MicrocausalityBound.AxiomAudit — Build-Time Transitive Axiom Gate

Verifies at compile time via `Lean.collectAxioms` that every designated audit target
(60 theorems plus the verified `RatQ` ordered-field instance — 61 targets total)
and every non-internal declaration in `MicrocausalityBound.*`
depends strictly on standard Lean 4 foundational axioms `[propext, Classical.choice, Quot.sound]`
— with **0 `sorryAx`**, **0 `Lean.ofReduceBool`** (no `native_decide`), and **0 custom `axiom`s**.
-/

-- Core ordered-field, parabola geometry, and gapless A_min / A_max / omega(k) targets (37 theorems + RatQ instance = 38)
#print axioms MicrocausalityBound.two_lt_add_inv
#print axioms MicrocausalityBound.CPair.im_sub_sq_num
#print axioms MicrocausalityBound.RatQ.instLinOrdFieldRatQ
#print axioms MicrocausalityBound.microcausality_equiv_parabola
#print axioms MicrocausalityBound.parabola_real_axis_nonneg
#print axioms MicrocausalityBound.convex_sq_identity
#print axioms MicrocausalityBound.parabola_convex
#print axioms MicrocausalityBound.parabola_tangent_identity
#print axioms MicrocausalityBound.parabola_tangent_num_nonpos
#print axioms MicrocausalityBound.parabola_tangent_ineq
#print axioms MicrocausalityBound.parabola_tangent_ineq_neg_im
#print axioms MicrocausalityBound.parabola_tangent_eq_iff
#print axioms MicrocausalityBound.cmm_sec241_implied
#print axioms MicrocausalityBound.cmm_relaxation_strictly_weaker
#print axioms MicrocausalityBound.robertson_kernel_im_num
#print axioms MicrocausalityBound.robertson_kernel_im_nonneg
#print axioms MicrocausalityBound.robertson_kernel_im_pos
#print axioms MicrocausalityBound.parabola_dilation_invariant
#print axioms MicrocausalityBound.upper_boundary_modulus_sq
#print axioms MicrocausalityBound.lower_boundary_re_identity
#print axioms MicrocausalityBound.single_valued_sqrt_parity
#print axioms MicrocausalityBound.upper_extremizer_taylor_coeff
#print axioms MicrocausalityBound.lower_extremizer_taylor_coeff
#print axioms MicrocausalityBound.residue_prefactor_neg
#print axioms MicrocausalityBound.lower_residue_nonneg
#print axioms MicrocausalityBound.upper_boundary_integrand_nonpos
#print axioms MicrocausalityBound.lower_boundary_integrand_nonpos
#print axioms MicrocausalityBound.upper_dual_algebraic_step
#print axioms MicrocausalityBound.lower_dual_residue_algebraic_step
#print axioms MicrocausalityBound.global_min_stationarity_pi_half
#print axioms MicrocausalityBound.global_min_deriv_factor_identity
#print axioms MicrocausalityBound.a_min_eq_two_cs_a3_min
#print axioms MicrocausalityBound.omega_a3_stationarity_pi_third
#print axioms MicrocausalityBound.physical_model_a4_sanity
#print axioms MicrocausalityBound.benchmark_B_exact_identity
#print axioms MicrocausalityBound.benchmark_A_rational_enclosure
#print axioms MicrocausalityBound.benchmark_C_rational_enclosure
#print axioms MicrocausalityBound.exact_rational_benchmark_certificates

-- Gapped dispersion and gapless 2D (a_4, a_6) algebraic identities & conditional scalar steps (23)
#print axioms MicrocausalityBound.gapped_lower_prefactor_pos
#print axioms MicrocausalityBound.gapped_lower_residue_nonpos
#print axioms MicrocausalityBound.gapped_cg2_min_algebraic_step
#print axioms MicrocausalityBound.unit_circle_pole_cancellation
#print axioms MicrocausalityBound.gapped_cg2_max_line_algebraic_step
#print axioms MicrocausalityBound.gapped_cg2_b0_cmm_algebraic_step
#print axioms MicrocausalityBound.quad_blaschke_boundary_modulus
#print axioms MicrocausalityBound.quad_extremizer_taylor_coeff
#print axioms MicrocausalityBound.gapped_a4_max_plane_algebraic_step
#print axioms MicrocausalityBound.gapped_a4_min_residue_nonneg
#print axioms MicrocausalityBound.depressed_cubic_scaling_equivalence
#print axioms MicrocausalityBound.bottom_arc_multiplier_pos_on_real
#print axioms MicrocausalityBound.bottom_arc_residue_nonpos
#print axioms MicrocausalityBound.bottom_arc_line_algebraic_step
#print axioms MicrocausalityBound.a6_min_horizontal_algebraic_step
#print axioms MicrocausalityBound.a6_min_cs0_exact_stationarity
#print axioms MicrocausalityBound.top_arc_line_algebraic_step
#print axioms MicrocausalityBound.top_arc_corner_slope_reduction
#print axioms MicrocausalityBound.a6_universal_lower_3d_cancellation
#print axioms MicrocausalityBound.a6_min_high_cs_corner_algebraic_step
#print axioms MicrocausalityBound.legendre_cg2_max_pos_scaling_step
#print axioms MicrocausalityBound.right_corner_cs0_negative_a6
#print axioms MicrocausalityBound.exact_rational_extended_benchmarks

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `MicrocausalityBound.two_lt_add_inv,
    `MicrocausalityBound.CPair.im_sub_sq_num,
    `MicrocausalityBound.RatQ.instLinOrdFieldRatQ,
    `MicrocausalityBound.microcausality_equiv_parabola,
    `MicrocausalityBound.parabola_real_axis_nonneg,
    `MicrocausalityBound.convex_sq_identity,
    `MicrocausalityBound.parabola_convex,
    `MicrocausalityBound.parabola_tangent_identity,
    `MicrocausalityBound.parabola_tangent_num_nonpos,
    `MicrocausalityBound.parabola_tangent_ineq,
    `MicrocausalityBound.parabola_tangent_ineq_neg_im,
    `MicrocausalityBound.parabola_tangent_eq_iff,
    `MicrocausalityBound.cmm_sec241_implied,
    `MicrocausalityBound.cmm_relaxation_strictly_weaker,
    `MicrocausalityBound.robertson_kernel_im_num,
    `MicrocausalityBound.robertson_kernel_im_nonneg,
    `MicrocausalityBound.robertson_kernel_im_pos,
    `MicrocausalityBound.parabola_dilation_invariant,
    `MicrocausalityBound.upper_boundary_modulus_sq,
    `MicrocausalityBound.lower_boundary_re_identity,
    `MicrocausalityBound.single_valued_sqrt_parity,
    `MicrocausalityBound.upper_extremizer_taylor_coeff,
    `MicrocausalityBound.lower_extremizer_taylor_coeff,
    `MicrocausalityBound.residue_prefactor_neg,
    `MicrocausalityBound.lower_residue_nonneg,
    `MicrocausalityBound.upper_boundary_integrand_nonpos,
    `MicrocausalityBound.lower_boundary_integrand_nonpos,
    `MicrocausalityBound.upper_dual_algebraic_step,
    `MicrocausalityBound.lower_dual_residue_algebraic_step,
    `MicrocausalityBound.global_min_stationarity_pi_half,
    `MicrocausalityBound.global_min_deriv_factor_identity,
    `MicrocausalityBound.a_min_eq_two_cs_a3_min,
    `MicrocausalityBound.omega_a3_stationarity_pi_third,
    `MicrocausalityBound.physical_model_a4_sanity,
    `MicrocausalityBound.benchmark_B_exact_identity,
    `MicrocausalityBound.benchmark_A_rational_enclosure,
    `MicrocausalityBound.benchmark_C_rational_enclosure,
    `MicrocausalityBound.exact_rational_benchmark_certificates,
    `MicrocausalityBound.gapped_lower_prefactor_pos,
    `MicrocausalityBound.gapped_lower_residue_nonpos,
    `MicrocausalityBound.gapped_cg2_min_algebraic_step,
    `MicrocausalityBound.unit_circle_pole_cancellation,
    `MicrocausalityBound.gapped_cg2_max_line_algebraic_step,
    `MicrocausalityBound.gapped_cg2_b0_cmm_algebraic_step,
    `MicrocausalityBound.quad_blaschke_boundary_modulus,
    `MicrocausalityBound.quad_extremizer_taylor_coeff,
    `MicrocausalityBound.gapped_a4_max_plane_algebraic_step,
    `MicrocausalityBound.gapped_a4_min_residue_nonneg,
    `MicrocausalityBound.depressed_cubic_scaling_equivalence,
    `MicrocausalityBound.bottom_arc_multiplier_pos_on_real,
    `MicrocausalityBound.bottom_arc_residue_nonpos,
    `MicrocausalityBound.bottom_arc_line_algebraic_step,
    `MicrocausalityBound.a6_min_horizontal_algebraic_step,
    `MicrocausalityBound.a6_min_cs0_exact_stationarity,
    `MicrocausalityBound.top_arc_line_algebraic_step,
    `MicrocausalityBound.top_arc_corner_slope_reduction,
    `MicrocausalityBound.a6_universal_lower_3d_cancellation,
    `MicrocausalityBound.a6_min_high_cs_corner_algebraic_step,
    `MicrocausalityBound.legendre_cg2_max_pos_scaling_step,
    `MicrocausalityBound.right_corner_cs0_negative_a6,
    `MicrocausalityBound.exact_rational_extended_benchmarks
  ]
  for n in targets do
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `MicrocausalityBound && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in MicrocausalityBound declaration {n}!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} designated audit targets (60 theorems + RatQ instance) + ALL {count} MicrocausalityBound.* declarations verified: 0 sorry, 0 native_decide, strictly [propext, Classical.choice, Quot.sound]."
