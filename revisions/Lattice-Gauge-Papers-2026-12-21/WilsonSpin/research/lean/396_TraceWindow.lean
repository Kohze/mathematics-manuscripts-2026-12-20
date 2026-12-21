import «02_TorusTests»
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Finset
noncomputable section
namespace TraceWindow396

-- Nonnegative counts, small average imply a good member of each fixed-size block grouping.
theorem select {ι : Type*} (I : Finset ι) (cost : ι → ℝ) (b : ℝ)
    (small : ∑ i ∈ I, cost i < I.card*b) :
    ∃ i ∈ I, cost i < b := by
  by_contra! h
  have H := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at H
  exact not_lt_of_ge H small

-- An exact finite bound for a Vandermonde inverse row acting on consecutive traces.
theorem row {ι : Type*} (I : Finset ι) (a z : ι → ℝ)
    (pos : ∀ i ∈ I, 0 ≤ a i) (M δ : ℝ) 
    (cost : (∑ i ∈ I, a i) ≤ M) (target : M*δ < ∑ i ∈ I, a i*z i)
    (hd : 0 ≤ δ) : ∃ i ∈ I, δ < z i := by
  by_contra! h
  have H := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (pos i hi)
  rw [← sum_mul] at H
  exact not_lt_of_ge (H.trans (mul_le_mul_of_nonneg_right cost hd)) target

theorem detect {ι : Type*} (I : Finset ι) (a z e : ι → ℂ) (v : ℂ)
    (eq : ∑ i ∈ I, a i * (z i - e i) = v)
    {δ : ℝ} (tail : ∀ i ∈ I, ‖e i‖ ≤ δ)
    (large : 2*δ*(∑ i ∈ I, ‖a i‖) < ‖v‖) :
    ∃ i ∈ I, δ < ‖z i‖ := by
  by_contra! h
  have B : ‖v‖ ≤ 2*δ*(∑ i ∈ I, ‖a i‖) := by
    rw [← eq, mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
    intro i hi
    rw [norm_mul, mul_comm (2*δ)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_le (z i) (e i), h i hi, tail i hi])
      (norm_nonneg _)
  exact not_lt_of_ge B large

-- A contour with vanishing log correction forces a fourth-power bound.
theorem disk {g r t δ : ℝ} (t0 : 0 < t) (r0 : 0 < r)
    (h : 4*log (r/t)-δ ≤ g) : -4*log t ≤ g+δ-4*log r := by
  rw [log_div r0.ne' t0.ne'] at h
  linarith

theorem clip {x b : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ b+ε) : x ≤ b := by
  by_contra! c
  linarith [h ((x-b)/2) (by linarith)]

end TraceWindow396
#print axioms TraceWindow396.select
#print axioms TraceWindow396.row
#print axioms TraceWindow396.detect
#print axioms TraceWindow396.disk
#print axioms TraceWindow396.clip