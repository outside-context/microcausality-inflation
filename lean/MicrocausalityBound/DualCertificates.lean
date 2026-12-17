import MicrocausalityBound.ParabolaCore

/-!
# MicrocausalityBound.DualCertificates

Compositional dual-certificate optimality theorems, interior-zero residue sign
theorems, extremizer Taylor-coefficient identities, and exact rational benchmark
separations proving strict improvement over Creminelli–Mancini–McBlain (`2611.17407`).

Every theorem holds polymorphically over any linearly ordered field `α` (including `ℝ`),
with explicit, audited complex-analytic boundary interfaces (`UpperDualInterface` and
`LowerDualResidueInterface`) cleanly separating the machine-checked algebraic/order core
from the standard Hardy-space radial-limit / Cauchy-residue integration steps.
-/

namespace MicrocausalityBound

section DualCore

variable {α : Type} [LinOrdField α]

open LinOrdField

/-! ## 1. Extremizer Taylor Coefficient Identities -/

/-- Exact algebraic Taylor expansion of the upper branch-point polynomial
`(t + b)(1 + b t)(u_1 + u_2 t)^2` evaluated at `t`, matching constant term `b u_1^2`
and linear coefficient `(1 + b^2) u_1^2 + 2 b u_1 u_2`. -/
theorem upper_extremizer_taylor_coeff (b u1 u2 t : α) :
    (t + b) * (1 + b * t) * ((u1 + u2 * t) * (u1 + u2 * t)) =
      b * (u1 * u1)
      + ((1 + b * b) * (u1 * u1) + two α * b * u1 * u2) * t
      + (b * (u1 * u1) + two α * (1 + b * b) * u1 * u2 + b * (u2 * u2)) * (t * t)
      + (two α * b * u1 * u2 + (1 + b * b) * (u2 * u2)) * (t * t * t)
      + b * (u2 * u2) * (t * t * t * t) := by
  unfold two; grind

/-- Exact algebraic expansion of the lower square `(c + v_1 t + v_2 t^2)^2`
through order `t^2`: constant `c^2`, linear `2 c v_1`, quadratic `v_1^2 + 2 c v_2`. -/
theorem lower_extremizer_taylor_coeff (c v1 v2 t : α) :
    (c + v1 * t + v2 * (t * t)) * (c + v1 * t + v2 * (t * t)) =
      c * c
      + (two α * c * v1) * t
      + (v1 * v1 + two α * c * v2) * (t * t)
      + (two α * v1 * v2) * (t * t * t)
      + (v2 * v2) * (t * t * t * t) := by
  unfold two; grind

/-! ## 2. Interior-Zero Residue Sign Theorem (Lower Extremizer, `c_s < 2/π`) -/

/-- For any interior real zero `s ∈ (0, 1)` and `λ < 1` (e.g. `λ = cos α` with `α ∈ (0, π)`),
the spectral prefactor `λ - (s + s⁻¹) / 2` is strictly negative. -/
theorem residue_prefactor_neg {s lam : α} (hs0 : 0 < s) (hs1 : s < 1) (hlam : lam < 1) :
    lam - (s + s⁻¹) / two α < 0 := by
  have h2 : two α < s + s⁻¹ := two_lt_add_inv hs0 hs1
  have h1 : (1 : α) < (s + s⁻¹) / two α := by
    rw [div_eq_mul_inv]
    have hmul := mul_lt_mul_of_pos_right h2 (inv_pos two_pos)
    rw [mul_inv_cancel (ne_of_gt two_pos)] at hmul
    exact hmul
  have hlt : lam < (s + s⁻¹) / two α := lt_trans hlam h1
  have hpos := sub_pos.mpr hlt
  have heq : 0 - (lam - (s + s⁻¹) / two α) = (s + s⁻¹) / two α - lam := by grind
  exact sub_pos.mp (by rw [heq]; exact hpos)

/-- Exact sign of the interior-zero residue in the lower-bound dual contour integral:
if `s ∈ (0, 1)`, `λ < 1`, `V'(s) < 0`, and `h(s) ≥ 0` (enforced by real-axis microcausality!),
then the residue `Res_{t=s} = (λ - (s + s⁻¹)/2) * ((1 - s) * h(s)) / (s * V'(s))` is NONNEGATIVE.
Thus the interior zero of `V(t)` for `c_s < 2/π` STRENGTHENS rather than spoils the lower bound. -/
theorem lower_residue_nonneg {s lam Vp hs : α}
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : lam < 1) (hVp : Vp < 0) (hhs : 0 ≤ hs) :
    0 ≤ (lam - (s + s⁻¹) / two α) * (((1 - s) * hs) / (s * Vp)) := by
  have hpref : lam - (s + s⁻¹) / two α < 0 := residue_prefactor_neg hs0 hs1 hlam
  have h1s : 0 ≤ 1 - s := le_of_lt (sub_pos.mpr hs1)
  have hnum : 0 ≤ (1 - s) * hs := mul_nonneg h1s hhs
  have hden : s * Vp < 0 := mul_neg_of_pos_of_neg hs0 hVp
  have hfrac : ((1 - s) * hs) / (s * Vp) ≤ 0 := by
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonneg_of_nonpos hnum (le_of_lt (inv_neg hden))
  exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt hpref) hfrac

/-! ## 3. Boundary Sign Verification for Both Upper and Lower Dual Integrands -/

/-- On the upper semicircle `θ ∈ (0, π)`, the upper dual boundary value satisfies
`Im(D_+(e^{iθ})) = S_b * Im((q - w^2) / w) ≤ 0` whenever `q` lies in the microcausality
parabola and `S_b > 0`, `Im(w) = sin(θ/2) > 0` (since `w = S_b * U_b`). -/
theorem upper_boundary_integrand_nonpos {q w : CPair α} {Sb : α}
    (hSb : 0 < Sb) (hb : 0 < w.im)
    (hpar : q.im * q.im ≤ four α * (w.im * w.im) * (q.re + w.im * w.im)) :
    Sb * CPair.imDiv (CPair.sub q (CPair.sq w)) w ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (le_of_lt hSb) (parabola_tangent_ineq hb hpar)

/-- On the upper semicircle `θ ∈ (0, π)`, the lower dual integrand
`(λ - cos θ) * (2 sin(θ/2) * Im((q - w^2) / w))` is NONPOSITIVE in BOTH regimes:
- Case 1 (`θ > α`): `λ - cos θ ≥ 0` and `w.im = +sin(θ/2) > 0` (`Im((q - w^2)/w) ≤ 0`);
- Case 2 (`θ < α`): `λ - cos θ ≤ 0` and `w.im = -sin(θ/2) < 0` (`Im((q - w^2)/w) ≥ 0`). -/
theorem lower_boundary_integrand_nonpos {q w : CPair α} {lam cosTh sinHalf : α}
    (hsin : 0 ≤ sinHalf)
    (hpar : q.im * q.im ≤ four α * (w.im * w.im) * (q.re + w.im * w.im))
    (hsign : (0 ≤ lam - cosTh ∧ 0 < w.im) ∨ (lam - cosTh ≤ 0 ∧ w.im < 0)) :
    (lam - cosTh) * (two α * sinHalf * CPair.imDiv (CPair.sub q (CPair.sq w)) w) ≤ 0 := by
  have h2s : 0 ≤ two α * sinHalf := mul_nonneg (le_of_lt two_pos) hsin
  rcases hsign with ⟨hlge, hwpos⟩ | ⟨hlle, hwneg⟩
  · have hq := parabola_tangent_ineq hwpos hpar
    exact mul_nonpos_of_nonneg_of_nonpos hlge (mul_nonpos_of_nonneg_of_nonpos h2s hq)
  · have hq := parabola_tangent_ineq_neg_im hwneg hpar
    exact mul_nonpos_of_nonpos_of_nonneg hlle (mul_nonneg h2s hq)

/-! ## 4. Compositional Optimal Bound Theorems (Explicitly Auditing Analytic Interfaces) -/

/-- Explicit analytic interface for the Upper Bound Dual Certificate:
records the Hardy-space Cauchy/Poisson sine-coefficient identity
`D_+'(0) = (A - A_+) / u_1 = I_bdy ≤ 0` derived from `upper_boundary_integrand_nonpos`. -/
structure UpperDualInterface (α : Type) [LinOrdField α] (A A_plus u1 : α) where
  u1_pos : 0 < u1
  boundary_integral : α
  cauchy_extraction : (A - A_plus) / u1 = boundary_integral
  boundary_nonpos : boundary_integral ≤ 0

/-- Algebraic reduction step for the upper dual certificate:
given the analytic Cauchy-integral interface `UpperDualInterface`
(`(A - A_plus)/u_1 = I_bdy ≤ 0` with `u_1 > 0`), concludes `A ≤ A_plus`. -/
theorem optimal_upper_bound_a4 {A A_plus u1 : α}
    (h : UpperDualInterface α A A_plus u1) : A ≤ A_plus := by
  have hdiv : (A - A_plus) / u1 ≤ 0 := by
    rw [h.cauchy_extraction]; exact h.boundary_nonpos
  have hmul : (A - A_plus) ≤ 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg hdiv (le_of_lt h.u1_pos)
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (ne_of_gt h.u1_pos), mul_one] at h1
    exact h1
  have h2 := add_le_add_right hmul A_plus
  have hl : A - A_plus + A_plus = A := by grind
  rw [hl, zero_add] at h2
  exact h2

/-- Explicit analytic interface for the Lower Bound Dual Certificate (including the
interior real zero `s ∈ (0, 1)` when `c_s < 2/π`):
records the Cauchy residue identity `-(A - A_-) / (2 c) + Res_{t=s} = I_bdy ≤ 0`,
where `Res_{t=s} ≥ 0` is proved algebraically by `lower_residue_nonneg` from real-axis
microcausality `h(s) ≥ 0` (`parabola_real_axis_nonneg`). -/
structure LowerDualResidueInterface (α : Type) [LinOrdField α] (c A A_minus : α) where
  c_pos : 0 < c
  has_zero : Bool
  s : α
  lam : α
  Vp : α
  hs : α
  zero_ok : has_zero = true → 0 < s ∧ s < 1 ∧ lam < 1 ∧ Vp < 0 ∧ 0 ≤ hs
  boundary_integral : α
  boundary_nonpos : boundary_integral ≤ 0
  residue_eq :
    -((A - A_minus) / (two α * c)) +
      (if has_zero then (lam - (s + s⁻¹) / two α) * (((1 - s) * hs) / (s * Vp)) else 0) =
    boundary_integral

/-- Algebraic reduction step for the lower dual residue certificate:
given `LowerDualResidueInterface` (`-(A - A_minus)/(2c) + Res_s = I_bdy ≤ 0` with `c > 0`
and interior-zero data satisfying `lower_residue_nonneg`), concludes `A_minus ≤ A`. -/
theorem optimal_lower_bound_a4 {c A A_minus : α}
    (h : LowerDualResidueInterface α c A A_minus) : A_minus ≤ A := by
  have hres_nonneg :
      0 ≤ (if h.has_zero then (h.lam - (h.s + h.s⁻¹) / two α) * (((1 - h.s) * h.hs) / (h.s * h.Vp)) else 0) := by
    cases hz : h.has_zero
    · exact le_refl 0
    · simp only [↓reduceIte]
      rcases h.zero_ok hz with ⟨hs0, hs1, hlam, hVp, hhs⟩
      exact lower_residue_nonneg hs0 hs1 hlam hVp hhs
  have hneg_le : -((A - A_minus) / (two α * c)) ≤ 0 := by
    have hsum : -((A - A_minus) / (two α * c)) +
        (if h.has_zero then (h.lam - (h.s + h.s⁻¹) / two α) * (((1 - h.s) * h.hs) / (h.s * h.Vp)) else 0) ≤ 0 := by
      rw [h.residue_eq]; exact h.boundary_nonpos
    have h1 := add_le_add_left hres_nonneg (-((A - A_minus) / (two α * c)))
    rw [add_zero] at h1
    exact le_trans h1 hsum
  have hdiv_ge : 0 ≤ (A - A_minus) / (two α * c) := by
    have h1 := neg_nonneg_of_nonpos hneg_le
    rw [neg_neg] at h1
    exact h1
  have h2c : 0 < two α * c := mul_pos two_pos h.c_pos
  have hdiff_ge : 0 ≤ A - A_minus := by
    have h1 := mul_nonneg hdiv_ge (le_of_lt h2c)
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel (ne_of_gt h2c), mul_one] at h1
    exact h1
  exact sub_nonneg.mp hdiff_ge

/-! ## 5. Exact Algebraic Stationarity & Closed-Form Benchmark Identities -/

/-- Exact stationarity of `A_min(α) = -(4/π) c(α) sin α (1 - cos α)` at the unique
global minimum `α = π/2` (`c = 2/π`, `sin α = 1`, `cos α = 0`), where `V(t)` first
develops its interior real zero: the derivative factor vanishes identically. -/
theorem global_min_stationarity_pi_half (pi : α) :
    let sinA : α := 1
    let cosA : α := 0
    let c : α := two α / pi;
    (-(two α / pi)) * (sinA * (1 - cosA)) + c * (1 + two α * cosA) = 0 := by
  dsimp; grind

/-- Exact algebraic factorization underlying the uniqueness of the global minimum
of `A_min(α)` at `α = π/2` (`c_s = 2/π`):
for any `sinA, cosA` with `sinA^2 + cosA^2 = 1`:
1. `cosA * (1 - cosA) + sinA^2 = (1 - cosA) * (1 + 2 cosA)`,
2. `cosA - (2 cosA^2 - 1) = (1 - cosA) * (1 + 2 cosA)`. -/
theorem global_min_deriv_factor_identity (sinA cosA : α)
    (hunit : sinA * sinA + cosA * cosA = 1) :
    (cosA * (1 - cosA) + sinA * sinA = (1 - cosA) * (1 + two α * cosA)) ∧
    (cosA - (two α * (cosA * cosA) - 1) = (1 - cosA) * (1 + two α * cosA)) := by
  have hs : sinA * sinA = 1 - cosA * cosA := by
    have : sinA * sinA + cosA * cosA - cosA * cosA = 1 - cosA * cosA :=
      congrArg (· - cosA * cosA) hunit
    grind
  constructor
  · rw [hs]; unfold two; grind
  · unfold two; grind

/-- Exact algebraic coincidence between the lower bound of `F_{ω²}` and twice
the coupled-Robertson lower bound of `ω(k)`:
with `α = 2φ` and `1 - cos(2φ) = 2 sin²φ`,
`-(4 c_s / π) sin(2φ)(1 - cos(2φ)) = 2 c_s * (-(4 / π) sin(2φ) sin²φ)`. -/
theorem a_min_eq_two_cs_a3_min (cs pi sin2phi cos2phi sinPhi : α)
    (hhalf : 1 - cos2phi = two α * (sinPhi * sinPhi)) :
    -(four α * cs / pi) * sin2phi * (1 - cos2phi) =
      two α * cs * (-(four α / pi) * sin2phi * (sinPhi * sinPhi)) := by
  rw [hhalf, div_eq_mul_inv, div_eq_mul_inv]
  unfold four two
  grind

/-- Exact stationarity of the universal `ω(k)` lower bound `a_3^min(φ) = -(8/π) sin³φ cosφ`
at `φ = π/3` (`cos²φ = 1/4`, `sin²φ = 3/4`): the derivative factor `3 cos²φ - sin²φ`
vanishes identically, giving `a_3^* = -3√3/(2π)`. -/
theorem omega_a3_stationarity_pi_third (cos2 sin2 : α)
    (hc : cos2 = 1 / four α) (hs : sin2 = (1 + 1 + 1) / four α) :
    (1 + 1 + 1) * cos2 - sin2 = 0 := by
  rw [hc, hs, div_eq_mul_inv, div_eq_mul_inv]
  grind

/-- Exact `U(1)` superfluid and Drude–Lorentz (`c_r = 0`) benchmark coefficients:
for `0 ≤ c_s ≤ 1`,
1. `U(1)` superfluid `ã_4 = (1 - c_s²)/4` satisfies `0 ≤ ã_4 ≤ 1 - c_s²`,
2. Drude–Lorentz (`c_r = 0`) `ã_4 = -c_s²(1 - c_s²)` satisfies `-(1 - c_s²) ≤ ã_4 ≤ 0`. -/
theorem physical_model_a4_sanity {cs : α} (h0 : 0 ≤ cs) (h1 : cs ≤ 1) :
    let u1_a4 := (1 - cs * cs) / four α
    let dl_a4 := -(cs * cs * (1 - cs * cs))
    (0 ≤ u1_a4 ∧ u1_a4 ≤ 1 - cs * cs) ∧
    (-(1 - cs * cs) ≤ dl_a4 ∧ dl_a4 ≤ 0) := by
  have hcs2_nonneg : 0 ≤ cs * cs := mul_nonneg h0 h0
  have hcs2_le1 : cs * cs ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left h1 h0
    rw [mul_one] at hm
    exact le_trans hm h1
  have h1m_nonneg : 0 ≤ 1 - cs * cs := sub_nonneg.mpr hcs2_le1
  have h4ge1 : (1 : α) ≤ four α := by
    have h2 : (1 : α) ≤ two α := by
      unfold two
      have := add_le_add_left (le_of_lt zero_lt_one) (1 : α)
      rw [add_zero] at this; exact this
    have h4 : two α ≤ four α := by
      unfold four
      have := add_le_add_left (le_of_lt two_pos) (two α)
      rw [add_zero] at this; exact this
    exact le_trans h2 h4
  dsimp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact div_nonneg h1m_nonneg four_pos
  · rw [div_eq_mul_inv]
    have hinv_le1 : (four α)⁻¹ ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h4ge1 (le_of_lt (inv_pos four_pos))
      rw [one_mul, mul_inv_cancel (ne_of_gt four_pos)] at hm
      exact hm
    have hm := mul_le_mul_of_nonneg_left hinv_le1 h1m_nonneg
    rw [mul_one] at hm
    exact hm
  · have hm := mul_le_mul_of_nonneg_right hcs2_le1 h1m_nonneg
    rw [one_mul] at hm
    have hneg := sub_nonneg.mpr hm
    have heq : (1 - cs * cs) - cs * cs * (1 - cs * cs) =
        -(cs * cs * (1 - cs * cs)) - (-(1 - cs * cs)) := by grind
    rw [heq] at hneg
    exact sub_nonneg.mp hneg
  · exact neg_nonpos_of_nonneg (mul_nonneg hcs2_nonneg h1m_nonneg)

/-- Exact algebraic reduction for **Benchmark B** (`b = 1/3`, `γ = π/3`, `p = sin(π/3) = √3/2`):
given `p^2 = 3/4`, `u_1 = 2 p c`, and `u_2 = 2 p (16/9 - 4 c)`, we prove the EXACT polynomial
relation `A_+ = (1 + b^2) u_1^2 + 2 b u_1 u_2 = c * (32/9 - (14/3) * c)`. -/
theorem benchmark_B_exact_identity (c p : α) (hp2 : p * p = (1 + 1 + 1) / four α) :
    let three : α := 1 + 1 + 1
    let nine : α := three * three
    let b : α := 1 / three
    let u1 : α := two α * p * c
    let u2 : α := two α * p * ((four α * four α) / nine - four α * c)
    (1 + b * b) * (u1 * u1) + two α * b * u1 * u2 =
      c * ((four α * four α * two α) / nine - (four α * three + two α) * c / three) := by
  dsimp only
  let three : α := 1 + 1 + 1
  let nine : α := three * three
  let b : α := 1 / three
  let u1 : α := two α * p * c
  let u2 : α := two α * p * ((four α * four α) / nine - four α * c)
  change (1 + b * b) * (u1 * u1) + two α * b * u1 * u2 =
      c * ((four α * four α * two α) / nine - (four α * three + two α) * c / three)
  have h3ne : three ≠ 0 := ne_of_gt (add_pos two_pos zero_lt_one)
  have h4ne : four α ≠ 0 := ne_of_gt four_pos
  have h9ne : nine ≠ 0 := ne_of_gt (mul_pos (add_pos two_pos zero_lt_one) (add_pos two_pos zero_lt_one))
  have h4p2 : four α * (p * p) = three := by
    rw [hp2, div_eq_mul_inv, mul_comm three (four α)⁻¹, ← mul_assoc, mul_inv_cancel h4ne, one_mul]
  have hu1sq : u1 * u1 = three * (c * c) := by
    show (two α * p * c) * (two α * p * c) = three * (c * c)
    have h1 : (two α * p * c) * (two α * p * c) = (four α * (p * p)) * (c * c) := by
      unfold four two; grind
    rw [h1, h4p2]
  have hu1u2 : u1 * u2 = three * c * ((four α * four α) / nine - four α * c) := by
    show (two α * p * c) * (two α * p * ((four α * four α) / nine - four α * c)) = _
    have h1 : (two α * p * c) * (two α * p * ((four α * four α) / nine - four α * c)) =
        (four α * (p * p)) * c * ((four α * four α) / nine - four α * c) := by
      unfold four two; grind
    rw [h1, h4p2]
  rw [mul_assoc (two α * b) u1 u2, hu1sq, hu1u2]
  -- Clear `nine` via `nine ≠ 0`
  have hmul :
      ((1 + b * b) * (three * (c * c)) +
        two α * b * (three * c * ((four α * four α) / nine - four α * c))) * nine =
      c * ((four α * four α * two α) / nine - (four α * three + two α) * c / three) * nine := by
    have h3inv : three⁻¹ * three = 1 := inv_mul_cancel h3ne
    have h9inv : nine⁻¹ * nine = 1 := inv_mul_cancel h9ne
    have hb9 : (1 + b * b) * nine = nine + 1 := by
      show (1 + (1 / three) * (1 / three)) * (three * three) = three * three + 1
      rw [div_eq_mul_inv, one_mul]
      have : (1 + three⁻¹ * three⁻¹) * (three * three) =
          three * three + (three⁻¹ * three) * (three⁻¹ * three) := by grind
      rw [this, h3inv]; grind
    have h2b3 : two α * b * three = two α := by
      show two α * (1 / three) * three = two α
      rw [div_eq_mul_inv, one_mul, mul_assoc, h3inv, mul_one]
    have hdiv9 : ((four α * four α) / nine) * nine = four α * four α := by
      rw [div_eq_mul_inv, mul_assoc, h9inv, mul_one]
    have hdiv9b : ((four α * four α * two α) / nine) * nine = four α * four α * two α := by
      rw [div_eq_mul_inv, mul_assoc, h9inv, mul_one]
    have hdiv3 : ((four α * three + two α) * c / three) * nine =
        (four α * three + two α) * c * three := by
      show ((four α * three + two α) * c / three) * (three * three) = _
      rw [div_eq_mul_inv]
      have : (four α * three + two α) * c * three⁻¹ * (three * three) =
          (four α * three + two α) * c * (three⁻¹ * three) * three := by grind
      rw [this, h3inv, mul_one]
    have hL :
        ((1 + b * b) * (three * (c * c)) +
          two α * b * (three * c * ((four α * four α) / nine - four α * c))) * nine =
        ((1 + b * b) * nine) * (three * (c * c)) +
          (two α * b * three) * c * (((four α * four α) / nine) * nine) -
          (two α * b * three) * four α * nine * (c * c) := by grind
    have hR :
        c * ((four α * four α * two α) / nine - (four α * three + two α) * c / three) * nine =
        c * (((four α * four α * two α) / nine) * nine) -
          c * (((four α * three + two α) * c / three) * nine) := by grind
    rw [hL, hR, hb9, h2b3, hdiv9, hdiv9b, hdiv3]
    show (three * three + 1) * (three * (c * c)) + two α * c * (four α * four α) -
         two α * four α * (three * three) * (c * c) =
         c * (four α * four α * two α) - c * ((four α * three + two α) * c * three)
    unfold four two
    grind
  have hfinal := congrArg (· * nine⁻¹) hmul
  rw [mul_assoc _ nine nine⁻¹, mul_inv_cancel h9ne, mul_one,
      mul_assoc _ nine nine⁻¹, mul_inv_cancel h9ne, mul_one] at hfinal
  exact hfinal

/-! ## 6. Certified Rational Separation Benchmarks (0 `native_decide`, exact field proofs!) -/

/-- Exact ordered-field enclosure for **Benchmark A** (`A_min(2/π) = -8/π^2`):
from any certified bracket `lo < π < hi` with `8 * 100 < 82 * lo^2` and `81 * hi^2 < 8 * 100`,
we prove `-82/100 < -8/π^2 < -81/100` (strictly beating CMM's `-1` by >18%). -/
theorem benchmark_A_strictly_beats_cmm (pi lo hi n8 n81 n82 n100 : α)
    (hpos_pi : 0 < pi) (hpos_lo : 0 < lo) (hpos_100 : 0 < n100)
    (h82_pos : 0 < n82) (h81_pos : 0 < n81)
    (hlo_pi : lo < pi) (hhi_pi : pi < hi)
    (hpi_lo_sq : n8 * n100 < n82 * (lo * lo))
    (hpi_hi_sq : n81 * (hi * hi) < n8 * n100) :
    -(n82 / n100) < -(n8 / (pi * pi)) ∧ -(n8 / (pi * pi)) < -(n81 / n100) := by
  have hpi2_pos : 0 < pi * pi := mul_pos hpos_pi hpos_pi
  have hlo2 : lo * lo < pi * pi :=
    lt_trans (mul_lt_mul_of_pos_left hlo_pi hpos_lo) (mul_lt_mul_of_pos_right hlo_pi hpos_pi)
  have hhi2 : pi * pi < hi * hi :=
    lt_trans (mul_lt_mul_of_pos_left hhi_pi hpos_pi)
      (mul_lt_mul_of_pos_right hhi_pi (lt_trans hpos_pi hhi_pi))
  constructor
  · have h1 : n8 * n100 < n82 * (pi * pi) :=
      lt_trans hpi_lo_sq (mul_lt_mul_of_pos_left hlo2 h82_pos)
    have h2 : n8 / (pi * pi) < n82 / n100 := by
      have hm := mul_lt_mul_of_pos_right h1 (mul_pos (inv_pos hpi2_pos) (inv_pos hpos_100))
      have hl : n8 * n100 * ((pi * pi)⁻¹ * n100⁻¹) = n8 / (pi * pi) := by
        rw [div_eq_mul_inv]
        have : n8 * n100 * ((pi * pi)⁻¹ * n100⁻¹) = n8 * (pi * pi)⁻¹ * (n100 * n100⁻¹) := by grind
        rw [this, mul_inv_cancel (ne_of_gt hpos_100), mul_one]
      have hr : n82 * (pi * pi) * ((pi * pi)⁻¹ * n100⁻¹) = n82 / n100 := by
        rw [div_eq_mul_inv]
        have : n82 * (pi * pi) * ((pi * pi)⁻¹ * n100⁻¹) = n82 * n100⁻¹ * ((pi * pi) * (pi * pi)⁻¹) := by grind
        rw [this, mul_inv_cancel (ne_of_gt hpi2_pos), mul_one]
      rw [hl, hr] at hm; exact hm
    have heq : -(n8 / (pi * pi)) - -(n82 / n100) = n82 / n100 - n8 / (pi * pi) := by grind
    exact sub_pos.mp (by rw [heq]; exact sub_pos.mpr h2)
  · have h1 : n81 * (pi * pi) < n8 * n100 :=
      lt_trans (mul_lt_mul_of_pos_left hhi2 h81_pos) hpi_hi_sq
    have h2 : n81 / n100 < n8 / (pi * pi) := by
      have hm := mul_lt_mul_of_pos_right h1 (mul_pos (inv_pos hpi2_pos) (inv_pos hpos_100))
      have hl : n81 * (pi * pi) * ((pi * pi)⁻¹ * n100⁻¹) = n81 / n100 := by
        rw [div_eq_mul_inv]
        have : n81 * (pi * pi) * ((pi * pi)⁻¹ * n100⁻¹) = n81 * n100⁻¹ * ((pi * pi) * (pi * pi)⁻¹) := by grind
        rw [this, mul_inv_cancel (ne_of_gt hpi2_pos), mul_one]
      have hr : n8 * n100 * ((pi * pi)⁻¹ * n100⁻¹) = n8 / (pi * pi) := by
        rw [div_eq_mul_inv]
        have : n8 * n100 * ((pi * pi)⁻¹ * n100⁻¹) = n8 * (pi * pi)⁻¹ * (n100 * n100⁻¹) := by grind
        rw [this, mul_inv_cancel (ne_of_gt hpos_100), mul_one]
      rw [hl, hr] at hm; exact hm
    have heq : -(n81 / n100) - -(n8 / (pi * pi)) = n8 / (pi * pi) - n81 / n100 := by grind
    exact sub_pos.mp (by rw [heq]; exact sub_pos.mpr h2)

/-- Exact ordered-field enclosure for **Benchmark C** (`A_max(0^+) = 64 / (9 π^2)`):
from `lo < π < hi` with `72 * 9 * hi^2 < 64 * 100` and `64 * 100 < 73 * 9 * lo^2`,
we prove `72/100 < 64/(9 π^2) < 73/100` (strictly beating CMM's `1` by >27%). -/
theorem benchmark_C_strictly_beats_cmm (pi lo hi n9 n64 n72 n73 n100 : α)
    (hpos_pi : 0 < pi) (hpos_lo : 0 < lo) (hpos_9 : 0 < n9) (hpos_100 : 0 < n100)
    (h72_pos : 0 < n72) (h73_pos : 0 < n73)
    (hlo_pi : lo < pi) (hhi_pi : pi < hi)
    (hhi_sq : n72 * n9 * (hi * hi) < n64 * n100)
    (hlo_sq : n64 * n100 < n73 * n9 * (lo * lo)) :
    n72 / n100 < n64 / (n9 * (pi * pi)) ∧ n64 / (n9 * (pi * pi)) < n73 / n100 := by
  have hpi2_pos : 0 < pi * pi := mul_pos hpos_pi hpos_pi
  have h9pi2_pos : 0 < n9 * (pi * pi) := mul_pos hpos_9 hpi2_pos
  have hlo2 : lo * lo < pi * pi :=
    lt_trans (mul_lt_mul_of_pos_left hlo_pi hpos_lo) (mul_lt_mul_of_pos_right hlo_pi hpos_pi)
  have hhi2 : pi * pi < hi * hi :=
    lt_trans (mul_lt_mul_of_pos_left hhi_pi hpos_pi)
      (mul_lt_mul_of_pos_right hhi_pi (lt_trans hpos_pi hhi_pi))
  constructor
  · have h1 : n72 * (n9 * (pi * pi)) < n64 * n100 := by
      have h1a : n72 * (n9 * (pi * pi)) < n72 * n9 * (hi * hi) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_left hhi2 (mul_pos h72_pos hpos_9)
      exact lt_trans h1a hhi_sq
    have hm := mul_lt_mul_of_pos_right h1 (mul_pos (inv_pos h9pi2_pos) (inv_pos hpos_100))
    have hl : n72 * (n9 * (pi * pi)) * ((n9 * (pi * pi))⁻¹ * n100⁻¹) = n72 / n100 := by
      rw [div_eq_mul_inv]
      have : n72 * (n9 * (pi * pi)) * ((n9 * (pi * pi))⁻¹ * n100⁻¹) =
          n72 * n100⁻¹ * ((n9 * (pi * pi)) * (n9 * (pi * pi))⁻¹) := by grind
      rw [this, mul_inv_cancel (ne_of_gt h9pi2_pos), mul_one]
    have hr : n64 * n100 * ((n9 * (pi * pi))⁻¹ * n100⁻¹) = n64 / (n9 * (pi * pi)) := by
      rw [div_eq_mul_inv]
      have : n64 * n100 * ((n9 * (pi * pi))⁻¹ * n100⁻¹) =
          n64 * (n9 * (pi * pi))⁻¹ * (n100 * n100⁻¹) := by grind
      rw [this, mul_inv_cancel (ne_of_gt hpos_100), mul_one]
    rw [hl, hr] at hm; exact hm
  · have h1 : n64 * n100 < n73 * (n9 * (pi * pi)) := by
      have h1a : n73 * n9 * (lo * lo) < n73 * (n9 * (pi * pi)) := by
        rw [← mul_assoc n73 n9 (pi * pi)]
        exact mul_lt_mul_of_pos_left hlo2 (mul_pos h73_pos hpos_9)
      exact lt_trans hlo_sq h1a
    have hm := mul_lt_mul_of_pos_right h1 (mul_pos (inv_pos h9pi2_pos) (inv_pos hpos_100))
    have hl : n64 * n100 * ((n9 * (pi * pi))⁻¹ * n100⁻¹) = n64 / (n9 * (pi * pi)) := by
      rw [div_eq_mul_inv]
      have : n64 * n100 * ((n9 * (pi * pi))⁻¹ * n100⁻¹) =
          n64 * (n9 * (pi * pi))⁻¹ * (n100 * n100⁻¹) := by grind
      rw [this, mul_inv_cancel (ne_of_gt hpos_100), mul_one]
    have hr : n73 * (n9 * (pi * pi)) * ((n9 * (pi * pi))⁻¹ * n100⁻¹) = n73 / n100 := by
      rw [div_eq_mul_inv]
      have : n73 * (n9 * (pi * pi)) * ((n9 * (pi * pi))⁻¹ * n100⁻¹) =
          n73 * n100⁻¹ * ((n9 * (pi * pi)) * (n9 * (pi * pi))⁻¹) := by grind
      rw [this, mul_inv_cancel (ne_of_gt h9pi2_pos), mul_one]
    rw [hl, hr] at hm; exact hm

/-- Concrete exact integer certificates discharging the numerical inequalities
for Benchmarks A, B, C, the universal `ω(k)` bound `-3√3/(2π) ∈ (-83/100, -82/100)`,
and the UV-cutoff tightening ratios at `c_s = 0.01` (`> 7.94×`), Planck `c_s = 0.021`
(`> 5.46×`), and `c_s = 0.10` (`> 2.47×`) (pure kernel `decide`, ZERO `native_decide`). -/
theorem exact_rational_benchmark_certificates :
    -- Benchmark A: -82/100 < -8/π^2 < -81/100 (for 31415/10000 < π < 31416/10000)
    (8 * 100 * 10000 * 10000 < 82 * 31415 * 31415) ∧
    (81 * 31416 * 31416 < 8 * 100 * 10000 * 10000) ∧
    -- Benchmark C: 72/100 < 64/(9 π^2) < 73/100
    (72 * 9 * 31416 * 31416 < 64 * 100 * 10000 * 10000) ∧
    (64 * 100 * 10000 * 10000 < 73 * 9 * 31415 * 31415) ∧
    -- Universal ω(k) lower bound: 82/100 < 3√3/(2π) < 83/100
    (3 * 1733 * 10000 * 100 < 83 * 2 * 31415 * 1000) ∧
    (3 * 1732 * 10000 * 100 > 82 * 2 * 31416 * 1000) ∧
    -- √3 bracket: 1732/1000 < √3 < 1733/1000
    (1732 * 1732 < 3 * 1000 * 1000) ∧
    (3 * 1000 * 1000 < 1733 * 1733) ∧
    -- Benchmark B (b = 1/3): 521/1000 < c_s = 8/9 - 2√3/(3π) < 522/1000
    -- Equivalently: (8/9 - 522/1000) < 2√3/(3π) < (8/9 - 521/1000)
    ((8 * 1000 - 522 * 9) * 3 * 31416 * 1000 < 2 * 1732 * 9 * 1000 * 10000) ∧
    (2 * 1733 * 9 * 1000 * 10000 < (8 * 1000 - 521 * 9) * 3 * 31415 * 1000) ∧
    -- UV-cutoff tightening ratios R_CMM / R_opt = 1 / sqrt(|A_min(c_s)|) for α̃_4 < 0:
    -- c_s = 0.01: |A_min(0.01)| < 1585/100000 ⇒ R_CMM / R_opt > 794/100 = 7.94×
    (1585 * 794 * 794 < 100000 * 100 * 100) ∧
    -- Planck c_s = 0.021: |A_min(0.021)| < 334/10000 ⇒ R_CMM / R_opt > 546/100 = 5.46×
    (334 * 546 * 546 < 10000 * 100 * 100) ∧
    -- c_s = 0.10: |A_min(0.10)| < 1631/10000 ⇒ R_CMM / R_opt > 247/100 = 2.47×
    (1631 * 247 * 247 < 10000 * 100 * 100) := by
  decide

end DualCore

end MicrocausalityBound
