import MicrocausalityBound.OrderedField

/-!
# MicrocausalityBound.ParabolaCore

Core algebraic and convex-geometric theorems for the exact microcausality
condition on squared dispersion relations `ω^2(k) = f(k^2)`:

  `|q| - Re(q) ≤ d`,  where `q = f(t)`, `d = |t| - Re(t) = 2 (Im k)^2`.

Main verified theorems (valid over ANY linearly ordered field `α`, in particular `ℝ` and `RatQ`):
1. `microcausality_equiv_parabola`: Squaring equivalence to the parabola `Y^2 ≤ 2 d X + d^2`.
2. `parabola_real_axis_nonneg`: On the real axis (`d = 0`), microcausality forces `Y = 0 ∧ X ≥ 0` (no tachyons).
3. `parabola_convex`: Exact convexity of the microcausality parabola region for all `d`.
4. `parabola_tangent_identity` & `parabola_tangent_ineq`: The exact supporting-hyperplane
   certificate `Im((q - w^2) / w) ≤ 0` for `Im(w) = b > 0` (and `≥ 0` for `Im(w) = -b < 0`),
   with equality iff `q = w^2` (`parabola_tangent_eq_iff`).
5. `cmm_sec241_implied` & `cmm_relaxation_strictly_weaker`: Exact proof that Creminelli–Mancini–McBlain's
   `2611.17407` Sec 2.4.1 relaxation `-Re(q) ≤ d/2` is strictly weaker than the parabola constraint.
6. `robertson_kernel_im_num` & `robertson_kernel_im_nonneg`: Exact positivity of the
   Robertson/typically-real kernel `Im(k / (1 - 2 t k + k^2)) ≥ 0` on the upper unit half-disc.
-/

namespace MicrocausalityBound

section Parabola

variable {α : Type} [LinOrdField α]

open LinOrdField

/-- Shorthand for `2 : α`. -/
abbrev two (α : Type) [LinOrdField α] : α := 1 + 1

/-- Shorthand for `4 : α`. -/
abbrev four (α : Type) [LinOrdField α] : α := two α + two α

/-- The exact microcausality parabola region: `X + d ≥ 0` and `Y^2 ≤ 2 d X + d^2`. -/
def InParabola (d : α) (q : CPair α) : Prop :=
  0 ≤ q.re + d ∧ q.im * q.im ≤ two α * d * q.re + d * d

/-- Square-root-free form of `|q| - Re(q) ≤ d`: `X + d ≥ 0` and `X^2 + Y^2 ≤ (X + d)^2`. -/
def MicrocausalSq (d : α) (q : CPair α) : Prop :=
  0 ≤ q.re + d ∧ q.re * q.re + q.im * q.im ≤ (q.re + d) * (q.re + d)

/-- Exact equivalence between `|q| - Re(q) ≤ d` (squared form) and the parabola `Y^2 ≤ 2 d X + d^2`. -/
theorem microcausality_equiv_parabola (d : α) (q : CPair α) :
    MicrocausalSq d q ↔ InParabola d q := by
  unfold MicrocausalSq InParabola
  have hexp : (q.re + d) * (q.re + d) = q.re * q.re + (two α * d * q.re + d * d) := by
    unfold two; grind
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hexp] at h2
    have h3 := add_le_add_left h2 (-(q.re * q.re))
    have hl : -(q.re * q.re) + (q.re * q.re + q.im * q.im) = q.im * q.im := by grind
    have hr : -(q.re * q.re) + (q.re * q.re + (two α * d * q.re + d * d)) =
        two α * d * q.re + d * d := by grind
    rw [hl, hr] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hexp]
    exact add_le_add_left h2 (q.re * q.re)

/-- Real-axis (`d = 0`, i.e., `Im k = 0`) microcausality forces `Im(ω^2) = 0` and `Re(ω^2) ≥ 0`. -/
theorem parabola_real_axis_nonneg (q : CPair α) (h : InParabola (0 : α) q) :
    q.im = 0 ∧ 0 ≤ q.re := by
  rcases h with ⟨hre, him⟩
  rw [add_zero] at hre
  have h0 : two α * (0 : α) * q.re + (0 : α) * (0 : α) = 0 := by grind
  rw [h0] at him
  exact ⟨eq_zero_of_sq_eq_zero (le_antisymm him (sq_nonneg q.im)), hre⟩

/-- Convex combination of two complex pairs. -/
def convexComb (t : α) (q1 q2 : CPair α) : CPair α :=
  ⟨t * q1.re + (1 - t) * q2.re, t * q1.im + (1 - t) * q2.im⟩

/-- Algebraic identity showing convexity of `y ↦ y^2`:
`t y1^2 + (1-t) y2^2 - (t y1 + (1-t) y2)^2 = t (1-t) (y1 - y2)^2`. -/
theorem convex_sq_identity (t y1 y2 : α) :
    t * (y1 * y1) + (1 - t) * (y2 * y2) -
      (t * y1 + (1 - t) * y2) * (t * y1 + (1 - t) * y2) =
    t * (1 - t) * ((y1 - y2) * (y1 - y2)) := by
  grind

/-- The microcausality parabola `InParabola d` is CONVEX: any convex combination of
two admissible points is admissible. -/
theorem parabola_convex {d t : α} {q1 q2 : CPair α}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : InParabola d q1) (h2 : InParabola d q2) :
    InParabola d (convexComb t q1 q2) := by
  have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rcases h1 with ⟨hx1, hy1⟩
  rcases h2 with ⟨hx2, hy2⟩
  unfold InParabola convexComb
  dsimp
  constructor
  · have hlin : t * (q1.re + d) + (1 - t) * (q2.re + d) =
        t * q1.re + (1 - t) * q2.re + d := by grind
    rw [← hlin]
    exact add_nonneg (mul_nonneg ht0 hx1) (mul_nonneg hs0 hx2)
  · have hcomb :
        t * (q1.im * q1.im) + (1 - t) * (q2.im * q2.im) ≤
        t * (two α * d * q1.re + d * d) + (1 - t) * (two α * d * q2.re + d * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hy1 ht0) (mul_le_mul_of_nonneg_left hy2 hs0)
    have hrhs :
        t * (two α * d * q1.re + d * d) + (1 - t) * (two α * d * q2.re + d * d) =
        two α * d * (t * q1.re + (1 - t) * q2.re) + d * d := by grind
    rw [hrhs] at hcomb
    have hsq_le :
        (t * q1.im + (1 - t) * q2.im) * (t * q1.im + (1 - t) * q2.im) ≤
        t * (q1.im * q1.im) + (1 - t) * (q2.im * q2.im) := by
      apply sub_nonneg.mp
      rw [convex_sq_identity]
      exact mul_nonneg (mul_nonneg ht0 hs0) (sq_nonneg (q1.im - q2.im))
    exact le_trans hsq_le hcomb

/-- Exact algebraic supporting-hyperplane identity for the parabola `Y^2 ≤ 4 b^2 (X + b^2)`:
`4 b (a Y - b X - b (a^2 + b^2)) = (Y^2 - 4 b^2 (X + b^2)) - (Y - 2 a b)^2`. -/
theorem parabola_tangent_identity (X Y a b : α) :
    four α * b * (a * Y - b * X - b * (a * a + b * b)) =
      (Y * Y - four α * (b * b) * (X + b * b)) - (Y - two α * a * b) * (Y - two α * a * b) := by
  unfold four two
  grind

/-- Core supporting-hyperplane certificate (numerator form):
If `b > 0` and `Y^2 ≤ 4 b^2 (X + b^2)`, then `a Y - b X - b (a^2 + b^2) ≤ 0` for ALL `a`. -/
theorem parabola_tangent_num_nonpos {X Y a b : α} (hb : 0 < b)
    (hpar : Y * Y ≤ four α * (b * b) * (X + b * b)) :
    a * Y - b * X - b * (a * a + b * b) ≤ 0 := by
  have h4b : 0 < four α * b := mul_pos four_pos hb
  apply nonpos_of_mul_nonpos_left h4b
  rw [parabola_tangent_identity]
  have h1 : Y * Y - four α * (b * b) * (X + b * b) ≤ 0 := by
    have hneg := neg_nonpos_of_nonneg (sub_nonneg.mpr hpar)
    have heq : -(four α * (b * b) * (X + b * b) - Y * Y) =
        Y * Y - four α * (b * b) * (X + b * b) := by grind
    rw [← heq]; exact hneg
  have h2 : -((Y - two α * a * b) * (Y - two α * a * b)) ≤ 0 :=
    neg_nonpos_of_nonneg (sq_nonneg _)
  rw [sub_eq_add_neg]
  have hsum := add_le_add h1 h2
  rw [add_zero] at hsum
  exact hsum

/-- Core supporting-hyperplane certificate (complex quotient form, `Im w = b > 0`):
If `q` lies in the microcausality parabola `Y^2 ≤ 4 b^2 (X + b^2)` and `w = a + i b` (`b > 0`),
then `Im((q - w^2) / w) ≤ 0`. -/
theorem parabola_tangent_ineq {q w : CPair α} (hb : 0 < w.im)
    (hpar : q.im * q.im ≤ four α * (w.im * w.im) * (q.re + w.im * w.im)) :
    CPair.imDiv (CPair.sub q (CPair.sq w)) w ≤ 0 := by
  unfold CPair.imDiv
  rw [CPair.im_sub_sq_num]
  exact div_nonpos_of_nonpos_of_pos (parabola_tangent_num_nonpos hb hpar)
    (CPair.normSq_pos_of_im_pos hb)

/-- Symmetric supporting-hyperplane certificate for `Im w = -b < 0`:
If `w.im < 0` and `q.im^2 ≤ 4 (w.im)^2 (q.re + (w.im)^2)`, then `Im((q - w^2) / w) ≥ 0`. -/
theorem parabola_tangent_ineq_neg_im {q w : CPair α} (hb : w.im < 0)
    (hpar : q.im * q.im ≤ four α * (w.im * w.im) * (q.re + w.im * w.im)) :
    0 ≤ CPair.imDiv (CPair.sub q (CPair.sq w)) w := by
  have hbp : 0 < -w.im := neg_pos_of_neg hb
  have hpar' : q.im * q.im ≤ four α * ((-w.im) * (-w.im)) * (q.re + (-w.im) * (-w.im)) := by
    have heq : (-w.im) * (-w.im) = w.im * w.im := by grind
    rw [heq]; exact hpar
  have hneg := parabola_tangent_num_nonpos (a := -w.re) hbp hpar'
  have hnum : (-w.re) * q.im - (-w.im) * q.re - (-w.im) * ((-w.re) * (-w.re) + (-w.im) * (-w.im)) =
      -(w.re * q.im - w.im * q.re - w.im * (w.re * w.re + w.im * w.im)) := by grind
  rw [hnum] at hneg
  have hge : 0 ≤ w.re * q.im - w.im * q.re - w.im * (w.re * w.re + w.im * w.im) := by
    have h1 := neg_nonneg_of_nonpos hneg
    rw [neg_neg] at h1
    exact h1
  unfold CPair.imDiv
  rw [CPair.im_sub_sq_num]
  exact div_nonneg hge (CPair.normSq_pos_of_im_neg hb)

/-- Exact equality characterization in the supporting-hyperplane certificate:
for `b > 0` and `q` in the parabola, the tangent functional vanishes iff `q = w^2`. -/
theorem parabola_tangent_eq_iff {X Y a b : α} (hb : 0 < b)
    (hpar : Y * Y ≤ four α * (b * b) * (X + b * b)) :
    a * Y - b * X - b * (a * a + b * b) = 0 ↔ X = a * a - b * b ∧ Y = two α * a * b := by
  constructor
  · intro heq
    have h0 := parabola_tangent_identity X Y a b
    rw [heq, mul_zero] at h0
    have hgap : Y * Y - four α * (b * b) * (X + b * b) ≤ 0 := by
      have hneg := neg_nonpos_of_nonneg (sub_nonneg.mpr hpar)
      have heq' : -(four α * (b * b) * (X + b * b) - Y * Y) =
          Y * Y - four α * (b * b) * (X + b * b) := by grind
      rw [← heq']; exact hneg
    have hsub : (Y - two α * a * b) * (Y - two α * a * b) =
        Y * Y - four α * (b * b) * (X + b * b) := by grind
    have hsq0 : (Y - two α * a * b) * (Y - two α * a * b) = 0 :=
      le_antisymm (by rw [hsub]; exact hgap) (sq_nonneg _)
    have hY0 : Y - two α * a * b = 0 := eq_zero_of_sq_eq_zero hsq0
    have hY : Y = two α * a * b := by grind
    have hbx : b * ((a * a - b * b) - X) = 0 := by
      unfold two at hY; grind
    have hdiff0 : (a * a - b * b) - X = 0 := by
      have h1 := congrArg (b⁻¹ * ·) hbx
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hb), one_mul, mul_zero] at h1
      exact h1
    exact ⟨by grind, hY⟩
  · rintro ⟨hX, hY⟩
    unfold two at hY
    grind

/-- Creminelli–Mancini–McBlain (`2611.17407` Sec 2.4.1) relaxation `-Re(q) ≤ b^2`
is immediately implied by the exact parabola constraint (`a = 0` specialization!). -/
theorem cmm_sec241_implied {q : CPair α} {b : α} (hb : 0 < b)
    (hpar : q.im * q.im ≤ four α * (b * b) * (q.re + b * b)) :
    -q.re ≤ b * b := by
  have ht := parabola_tangent_num_nonpos (a := 0) hb hpar
  have h1 : b * (-q.re - b * b) ≤ 0 := by
    have heq : b * (-q.re - b * b) = 0 * q.im - b * q.re - b * (0 * 0 + b * b) := by grind
    rw [heq]; exact ht
  have h2 := nonpos_of_mul_nonpos_left hb h1
  have h3 := add_le_add_right h2 (b * b)
  have hl : -q.re - b * b + b * b = -q.re := by grind
  rw [hl, zero_add] at h3
  exact h3

/-- Exact rational witness proving that the CMM Sec 2.4.1 relaxation `-Re(q) ≤ b^2`
is STRICTLY WEAKER than exact microcausality `InParabola (2 b^2) q`:
at `b = 1`, `q = (-1/2) + 2i` satisfies `-Re(q) = 1/2 ≤ 1` yet fails `Y^2 ≤ 4(X + 1)` (`4 > 2`). -/
theorem cmm_relaxation_strictly_weaker :
    let b : RatQ := RatQ.ofInt 1
    let q : CPair RatQ := ⟨RatQ.mk (-1) 2 (by decide), RatQ.ofInt 2⟩
    (-q.re ≤ b * b) ∧ ¬ (q.im * q.im ≤ four RatQ * (b * b) * (q.re + b * b)) := by
  dsimp
  constructor
  · show RatQ.leRaw (RatQ.negRaw ⟨-1, 2, by decide⟩) (RatQ.mulRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩)
    unfold RatQ.leRaw RatQ.negRaw RatQ.mulRaw; decide
  · intro h
    have h4 : four RatQ = RatQ.ofInt 4 := by
      apply Quotient.sound
      show RawRat.equiv (RatQ.addRaw (RatQ.addRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩)
                                     (RatQ.addRaw ⟨1, 1, by decide⟩ ⟨1, 1, by decide⟩))
                        ⟨4, 1, by decide⟩
      unfold RawRat.equiv RatQ.addRaw; decide
    have hrhs : four RatQ * (RatQ.ofInt 1 * RatQ.ofInt 1) *
        (RatQ.mk (-1) 2 (by decide) + RatQ.ofInt 1 * RatQ.ofInt 1) = RatQ.ofInt 2 := by
      rw [h4]
      apply Quotient.sound
      show RawRat.equiv _ ⟨2, 1, by decide⟩
      unfold RawRat.equiv RatQ.mulRaw RatQ.addRaw; decide
    have hlhs : RatQ.ofInt 2 * RatQ.ofInt 2 = RatQ.ofInt 4 := by
      apply Quotient.sound
      show RawRat.equiv (RatQ.mulRaw ⟨2, 1, by decide⟩ ⟨2, 1, by decide⟩) ⟨4, 1, by decide⟩
      unfold RawRat.equiv RatQ.mulRaw; decide
    rw [hlhs, hrhs] at h
    have hraw : RatQ.leRaw ⟨4, 1, by decide⟩ ⟨2, 1, by decide⟩ := h
    unfold RatQ.leRaw at hraw; dsimp at hraw; omega

/-- Exact Robertson/typically-real kernel numerator identity:
for `k = x + i y` and real `t`,
`Im(k * conj(1 - 2 t k + k^2)) = y * (1 - (x^2 + y^2))`. -/
theorem robertson_kernel_im_num (k : CPair α) (t : α) :
    let denom : CPair α :=
      CPair.add (CPair.sub ⟨1, 0⟩ ⟨two α * t * k.re, two α * t * k.im⟩) (CPair.sq k)
    k.im * denom.re - k.re * denom.im = k.im * (1 - (k.re * k.re + k.im * k.im)) := by
  dsimp [CPair.add, CPair.sub, CPair.sq, CPair.mul, two]
  grind

/-- Feasibility of the Robertson kernel on the upper unit half-disc:
if `Im k ≥ 0`, `|k|^2 ≤ 1`, and `1 - 2 t k + k^2 ≠ 0` (positive norm-squared),
then `Im(k / (1 - 2 t k + k^2)) ≥ 0`. -/
theorem robertson_kernel_im_nonneg {k : CPair α} {t : α}
    (hy : 0 ≤ k.im) (hdisc : k.re * k.re + k.im * k.im ≤ 1)
    (hden : 0 < CPair.normSq (CPair.add (CPair.sub ⟨1, 0⟩ ⟨two α * t * k.re, two α * t * k.im⟩) (CPair.sq k))) :
    0 ≤ CPair.imDiv k (CPair.add (CPair.sub ⟨1, 0⟩ ⟨two α * t * k.re, two α * t * k.im⟩) (CPair.sq k)) := by
  unfold CPair.imDiv
  rw [robertson_kernel_im_num]
  exact div_nonneg (mul_nonneg hy (sub_nonneg.mpr hdisc)) hden

/-- Strict positivity of the Robertson kernel on the open upper unit half-disc:
if `Im k > 0`, `|k|^2 < 1`, and `1 - 2 t k + k^2 ≠ 0`, then `Im(k / (1 - 2 t k + k^2)) > 0`. -/
theorem robertson_kernel_im_pos {k : CPair α} {t : α}
    (hy : 0 < k.im) (hdisc : k.re * k.re + k.im * k.im < 1)
    (hden : 0 < CPair.normSq (CPair.add (CPair.sub ⟨1, 0⟩ ⟨two α * t * k.re, two α * t * k.im⟩) (CPair.sq k))) :
    0 < CPair.imDiv k (CPair.add (CPair.sub ⟨1, 0⟩ ⟨two α * t * k.re, two α * t * k.im⟩) (CPair.sq k)) := by
  unfold CPair.imDiv
  rw [robertson_kernel_im_num, div_eq_mul_inv]
  exact mul_pos (mul_pos hy (sub_pos.mpr hdisc)) (inv_pos hden)

/-- Exact dilation invariance of the microcausality parabola:
if `q = f(r t)` satisfies `InParabola (r * d) q` for `r > 0`, then the dilated
value `q / r = (1/r) f(r t)` satisfies `InParabola d (q / r)`.
This underlies the dilation reduction `f_r(t) = r⁻¹ f(r t) ∈ F_{ω²}` that
reduces arbitrary `H¹` admissible functions to functions holomorphic on a
neighborhood of the closed unit disc. -/
theorem parabola_dilation_invariant {r d : α} {q : CPair α}
    (hr : 0 < r) (hpar : InParabola (r * d) q) :
    InParabola d ⟨q.re / r, q.im / r⟩ := by
  rcases hpar with ⟨h1, h2⟩
  have hrinv : 0 < r⁻¹ := inv_pos hr
  have hr2inv : 0 < r⁻¹ * r⁻¹ := mul_pos hrinv hrinv
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel (ne_of_gt hr)
  unfold InParabola
  dsimp
  constructor
  · have hm := mul_nonneg h1 (le_of_lt hrinv)
    have heq : (q.re + r * d) * r⁻¹ = q.re / r + d := by
      rw [div_eq_mul_inv, right_distrib, mul_assoc r d r⁻¹, mul_comm d r⁻¹, ← mul_assoc, hrr, one_mul]
    rw [← heq]; exact hm
  · have hm := mul_le_mul_of_nonneg_right h2 (le_of_lt hr2inv)
    have hl : (q.im * q.im) * (r⁻¹ * r⁻¹) = (q.im / r) * (q.im / r) := by
      rw [div_eq_mul_inv]; grind
    have hrhs : (two α * (r * d) * q.re + (r * d) * (r * d)) * (r⁻¹ * r⁻¹) =
        two α * d * (q.re / r) + d * d := by
      rw [div_eq_mul_inv]
      have hsub1 : two α * (r * d) * q.re * (r⁻¹ * r⁻¹) = two α * d * (q.re * r⁻¹) * (r * r⁻¹) := by
        unfold two; grind
      have hsub2 : (r * d) * (r * d) * (r⁻¹ * r⁻¹) = (d * d) * (r * r⁻¹) * (r * r⁻¹) := by grind
      rw [right_distrib, hsub1, hsub2, hrr, mul_one, mul_one, mul_one]
    rw [hl, hrhs] at hm
    exact hm

/-- Exact unit-circle boundary cancellation for the upper branch-point extremizer:
for `t = c + i s` on the unit circle (`c^2 + s^2 = 1`),
`(t + b)(1 + b t) = t * (1 + b^2 + 2 b c)`. -/
theorem upper_boundary_modulus_sq (b c s : α) (hunit : c * c + s * s = 1) :
    CPair.mul ⟨c + b, s⟩ ⟨1 + b * c, b * s⟩ =
      ⟨c * (1 + b * b + two α * b * c), s * (1 + b * b + two α * b * c)⟩ := by
  unfold CPair.mul two
  dsimp
  congr 1
  · have hlhs : (c + b) * (1 + b * c) - s * (b * s) =
        c * (1 + b * b) + b * ((c * c + s * s) + c * c - s * s) := by grind
    rw [hunit] at hlhs
    have hcs : (1 : α) + c * c - s * s = (1 + 1) * (c * c) := by
      have : (1 : α) = c * c + s * s := hunit.symm
      rw [this]; grind
    rw [hlhs, hcs]; grind
  · grind

/-- Exact unit-circle `(1 - t)` boundary identity for the lower extremizer:
with `c = cos θ = ch^2 - sh^2`, `s = sin θ = 2 ch sh`, `ch^2 + sh^2 = 1`,
and `w = (ch + i sh) * V`, we have `Re((1 - t) * V) = 2 * sh * Im(w)`. -/
theorem lower_boundary_re_identity (ch sh : α) (V : CPair α)
    (hunit : ch * ch + sh * sh = 1) :
    let t : CPair α := ⟨ch * ch - sh * sh, two α * ch * sh⟩
    let w : CPair α := CPair.mul ⟨ch, sh⟩ V
    (CPair.mul (CPair.sub ⟨1, 0⟩ t) V).re = two α * sh * w.im := by
  dsimp [CPair.mul, CPair.sub, two]
  have h1 : (1 : α) - (ch * ch - sh * sh) = (1 + 1) * (sh * sh) := by
    have : (1 : α) = ch * ch + sh * sh := hunit.symm
    rw [this]; grind
  rw [h1]
  grind

/-- Parity dichotomy for single-valued holomorphic square roots:
in any ordered field, `a^2 = b^2 → a = b ∨ a = -b`.
Applied to `ω(-k)^2 = ω(k)^2` on the connected unit disc, every single-valued
square root of an even `ω^2(k)` is either purely odd (Type I) or purely even
(Type II, forcing `c_s = 0`). -/
theorem single_valued_sqrt_parity {a b : α} (h : a * a = b * b) :
    a = b ∨ a = -b := by
  have hdiff : (a - b) * (a + b) = 0 := by
    have hexp : (a - b) * (a + b) = a * a - b * b := by grind
    rw [hexp, h, sub_self]
  by_cases h1 : a - b = 0
  · left
    have := add_le_add_right (le_refl (a - b)) b
    grind
  · right
    have h2 : a + b = 0 := by
      have hm := congrArg ((a - b)⁻¹ * ·) hdiff
      rw [← mul_assoc, inv_mul_cancel h1, one_mul, mul_zero] at hm
      exact hm
    exact (neg_eq_of_add_eq_zero (by rw [add_comm]; exact h2)).symm

end Parabola

end MicrocausalityBound
