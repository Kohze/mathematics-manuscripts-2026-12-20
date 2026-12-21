import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The constrained quadratic variation in the splitting formula.
This is the actual infimum over integrable allocations of a random
scalar, without a finiteness assumption on the probability space. -/
noncomputable section
namespace TransportAudit.Harmonic
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R k : Ω → ℝ}

structure Curvature (μ : Measure Ω) (R : Ω → ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 < R x
  finite : Integrable R μ
  reciprocal : Integrable (fun x => (R x)⁻¹) μ

def H (μ : Measure Ω) (R : Ω → ℝ) := (∫ x, (R x)⁻¹ ∂μ)⁻¹

def opt (μ : Measure Ω) (R : Ω → ℝ) (x : Ω) := H μ R * (R x)⁻¹

structure Admissible (μ : Measure Ω) (R k : Ω → ℝ) : Prop where
  finite : Integrable k μ
  energy : Integrable (fun x => R x * (k x)^2) μ
  mean : ∫ x, k x ∂μ = 1

def price (μ : Measure Ω) (R k : Ω → ℝ) :=
  ∫ x, R x * (k x)^2 - R x ∂μ

def variation (μ : Measure Ω) (R : Ω → ℝ) :=
  sInf (price μ R '' {k | Admissible μ R k})

theorem inv_pos (h : Curvature μ R) : 0 < ∫ x, (R x)⁻¹ ∂μ := by
  have hn : 0 ≤ᵐ[μ] (fun x => (R x)⁻¹) := by
    filter_upwards [h.pos] with x hx
    exact (inv_pos_of_pos hx).le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro e
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn h.reciprocal).mp e.symm
  obtain ⟨x,hx,hz'⟩ := (h.pos.and hz).exists
  exact (inv_pos_of_pos hx).ne' hz'

omit [IsProbabilityMeasure μ] in
lemma opt_id (h : Curvature μ R) :
    (fun x => R x * (opt μ R x)^2) =ᵐ[μ]
    (fun x => H μ R ^ 2 * (R x)⁻¹) := by
  filter_upwards [h.pos] with x hx
  unfold opt
  field_simp

lemma opt_feasible (h : Curvature μ R) : Admissible μ R (opt μ R) := by
  refine ⟨h.reciprocal.const_mul _, (integrable_congr (opt_id h)).mpr
    (h.reciprocal.const_mul _), ?_⟩
  unfold opt
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (inv_pos h).ne'

lemma opt_price (h : Curvature μ R) :
    price μ R (opt μ R) = H μ R - ∫ x, R x ∂μ := by
  unfold price
  rw [integral_sub (opt_feasible h).energy h.finite,
    integral_congr_ae (opt_id h), integral_const_mul]
  have hi := inv_pos h
  unfold H
  field_simp

/-- Exact defect, including the probability integrals. -/
theorem square (h : Curvature μ R) (a : Admissible μ R k) :
    Integrable (fun x => R x * (k x - opt μ R x)^2) μ ∧
    (∫ x, R x * (k x - opt μ R x)^2 ∂μ) =
      price μ R k - (H μ R - ∫ x, R x ∂μ) := by
  have same : (fun x => R x * (k x - opt μ R x)^2) =ᵐ[μ]
      (fun x => (R x * (k x)^2 - (2 * H μ R) * k x) + H μ R ^ 2 * (R x)⁻¹) := by
    filter_upwards [h.pos] with x hx
    unfold opt
    field_simp
    ring
  have h2 := a.finite.const_mul (2 * H μ R)
  have h3 := h.reciprocal.const_mul (H μ R ^ 2)
  have h4 : Integrable (fun x => R x * (k x)^2 - (2 * H μ R) * k x) μ := a.energy.sub h2
  refine ⟨(integrable_congr same).mpr ((a.energy.sub h2).add h3), ?_⟩
  rw [integral_congr_ae same, integral_add h4 h3,
    integral_sub a.energy h2, integral_const_mul, integral_const_mul, a.mean]
  unfold price
  rw [integral_sub a.energy h.finite]
  have hi := inv_pos h
  unfold H
  field_simp
  ring

theorem lower (h : Curvature μ R) (a : Admissible μ R k) :
    H μ R - (∫ x, R x ∂μ) ≤ price μ R k := by
  apply sub_nonneg.mp
  rw [← (square h a).2]
  apply integral_nonneg_of_ae
  filter_upwards [h.pos] with x hx
  exact mul_nonneg hx.le (sq_nonneg _)

theorem minimum (h : Curvature μ R) :
    variation μ R = H μ R - ∫ x, R x ∂μ := by
  apply IsLeast.csInf_eq
  exact ⟨⟨opt μ R, opt_feasible h, opt_price h⟩, by
    rintro _ ⟨k,hk,rfl⟩
    exact lower h hk⟩

theorem unique (h : Curvature μ R) (a : Admissible μ R k)
    (e : price μ R k = variation μ R) : k =ᵐ[μ] opt μ R := by
  have hh : 0 ≤ᵐ[μ] (fun x => R x * (k x - opt μ R x)^2) := by
    filter_upwards [h.pos] with x hx
    exact mul_nonneg hx.le (sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hh (square h a).1).mp
    (by rw [(square h a).2, e, minimum h, sub_self])
  filter_upwards [h.pos, he] with x hx hz
  change R x * (k x - opt μ R x)^2 = 0 at hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hx.ne'))

lemma unit_feasible (h : Curvature μ R) : Admissible μ R (fun _ => 1) := by
  exact ⟨integrable_const _, by simpa using h.finite, by simp⟩

/-- A nonconstant positive curvature forces a genuine improvement. -/
theorem strict (h : Curvature μ R) (nc : ¬∃ r, R =ᵐ[μ] (fun _ => r)) :
    variation μ R < 0 := by
  have h0 : price μ R (fun _ => 1) = 0 := by simp [price]
  have hn : variation μ R ≤ 0 := by
    rw [minimum h, ← h0]
    exact lower h (unit_feasible h)
  refine lt_of_le_of_ne hn (fun he => nc ⟨H μ R, ?_⟩)
  have hu := unique h (unit_feasible h) (h0.trans he.symm)
  filter_upwards [h.pos, hu] with x hx he'
  change 1 = H μ R * (R x)⁻¹ at he'
  field_simp at he'
  exact he'

end TransportAudit.Harmonic
