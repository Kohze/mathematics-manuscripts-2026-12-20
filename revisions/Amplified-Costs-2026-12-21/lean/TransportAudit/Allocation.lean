import TransportAudit.Harmonic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! Conditional allocation after moving the early piece. The product variables
are x and y. Integrating an allocation w(x,y) in x must leave y. Both input
laws can be arbitrary probabilities on the real line. -/
noncomputable section
namespace TransportAudit.Allocation
open MeasureTheory Filter Topology TransportAudit.Harmonic
abbrev Ω := ℝ × ℝ
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ → ℝ} {w : Ω → ℝ}

structure UnitMoment (ν : Measure ℝ) : Prop where
  first : Integrable (fun y => y) ν
  second : Integrable (fun y => y^2) ν
  unit : ∫ y, y^2 ∂ν = 1

structure Feasible (μ ν : Measure ℝ) (w : Ω → ℝ) : Prop where
  finite : Integrable w (μ.prod ν)
  conditional : ∀ᵐ y ∂ν, (∫ x, w (x,y) ∂μ) = y

def trial (μ : Measure ℝ) (R : ℝ → ℝ) (z : Ω) := opt μ R z.1 * z.2
def cut (n : ℕ) (y : ℝ) := if |y| ≤ (n : ℝ) then y else 0
def mass (n : ℕ) (y : ℝ) := cut n y * y

theorem feasible (h : Curvature μ R) (u : UnitMoment ν) :
    Feasible μ ν (trial μ R) := by
  refine ⟨(opt_feasible h).finite.mul_prod u.first, ae_of_all _ (fun y => ?_)⟩
  simp [trial, integral_mul_const, (opt_feasible h).mean]

theorem cut_measurable (n : ℕ) : Measurable (cut n) := by
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem cut_bounded (n : ℕ) (y : ℝ) : ‖cut n y‖ ≤ (n : ℝ) := by
  simp only [cut, Real.norm_eq_abs]
  split
  · assumption
  · simp

theorem cut_sq (n : ℕ) (y : ℝ) : (cut n y)^2 = mass n y := by
  unfold mass cut
  split <;> ring

omit [IsProbabilityMeasure ν] in
theorem mass_limit (u : UnitMoment ν) :
    Tendsto (fun n => ∫ y, mass n y ∂ν) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => ∫ y, mass n y ∂ν) atTop (𝓝 (∫ y, y^2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => y^2)
      (fun n => ((cut_measurable n).mul measurable_id).aestronglyMeasurable) u.second
      (fun n => ae_of_all _ (fun y => ?_)) (ae_of_all _ (fun y => ?_))
    · rw [Real.norm_eq_abs, ← cut_sq, abs_of_nonneg (sq_nonneg _)]
      unfold cut
      split <;> simp [sq_nonneg]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⌈|y|⌉₊)] with n hn
      simp [mass, cut, (Nat.le_of_ceil_le hn : |y| ≤ n), pow_two]
  rwa [u.unit] at hh

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem scaled_finite (n : ℕ) (a : Feasible μ ν w) :
    Integrable (fun z => cut n z.2 * w z) (μ.prod ν) :=
  a.finite.bdd_mul ((cut_measurable n).comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ (fun z => cut_bounded n z.2))

theorem conditional_pairing (n : ℕ) (a : Feasible μ ν w) :
    (∫ z, cut n z.2 * w z ∂μ.prod ν) = ∫ y, mass n y ∂ν := by
  rw [integral_prod_symm _ (scaled_finite n a)]
  apply integral_congr_ae
  filter_upwards [a.conditional] with y hy
  rw [integral_const_mul, hy]
  rfl

omit [IsProbabilityMeasure ν] in
theorem mass_finite (u : UnitMoment ν) (n : ℕ) : Integrable (mass n) ν :=
  u.first.bdd_mul (cut_measurable n).aestronglyMeasurable (ae_of_all _ (cut_bounded n))

def base (μ : Measure ℝ) (R : ℝ → ℝ) (f : ℝ → ℝ) (z : Ω) :=
  (H μ R ^ 2 * (R z.1)⁻¹) * f z.2

omit [IsProbabilityMeasure μ] in
theorem base_finite (h : Curvature μ R) {f : ℝ → ℝ} (hi : Integrable f ν) :
    Integrable (base μ R f) (μ.prod ν) :=
  (h.reciprocal.const_mul _).mul_prod hi

theorem base_value (h : Curvature μ R) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (f : ℝ → ℝ) : (∫ z, base μ R f z ∂μ.prod ν) = H μ R * ∫ y, f y ∂ν := by
  unfold base
  rw [integral_prod_mul (fun x => H μ R ^ 2 * (R x)⁻¹) f, integral_const_mul]
  have hi := inv_pos h
  unfold H
  field_simp

theorem mean_value (h : Curvature μ R) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ z : Ω, R z.1 ∂μ.prod ν) = ∫ x, R x ∂μ := by
  rw [integral_prod _ (h.finite.comp_fst ν)]
  simp

end TransportAudit.Allocation
