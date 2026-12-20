import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset Real
noncomputable section
namespace StoppedPath

/-- A terminal bound on the sum of geometric square roots of the scales. -/
theorem geometric (n : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (step : ∀ i, 2 * r i ≤ r (i+1)) :
    ∑ i ∈ range (n+1), r i ≤ 2 * r n := by
  induction n with
  | zero => simp only [sum_range_succ, sum_range_zero, zero_add]; linarith [hr 0]
  | succ n =>
    rw [sum_range_succ]
    linarith [step n]

theorem path (n : ℕ) (r v : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (step : ∀ i, 2 * r i ≤ r (i+1)) :
    ∃ k ∈ range (n+1), ∑ i ∈ range (n+1), r i ^ 2 * v i ≤
      2 * (r n * (r k * v k)) := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (n+1)) (fun i => r i * v i)
    ⟨n, mem_range.mpr (by omega)⟩
  refine ⟨k,hk,?_⟩
  calc
    _ ≤ (∑ i ∈ range (n+1), r i) * (r k * v k) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmax i hi) (hr i)
    _ ≤ 2 * r n * (r k * v k) :=
      mul_le_mul_of_nonneg_right (geometric n r hr step) (mul_nonneg (hr k) (hv k))
    _ = _ := by ring

/-- Stopping may depend on all previous increments. -/
theorem stopped (n : ℕ) (r v : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i) (step : ∀ i, 2 * r i ≤ r (i+1)) :
    (∑ i ∈ range (n+1), r i ^ 2 * v i) ^ q ≤
      (2 : ℝ) ^ q * ∑ i ∈ range (n+1), (r i ^ 2) ^ q * (1 + (v i ^ 2) ^ q) := by
  obtain ⟨k,hk,hs⟩ := path n r v hr hv step
  have hn : n ∈ range (n+1) := mem_range.mpr (by omega)
  let f := fun i => (r i ^ 2) ^ q * (1 + (v i ^ 2) ^ q)
  have hf : ∀ i ∈ range (n+1), 0 ≤ f i := by
    intro i _
    unfold f
    positivity
  have ht : 0 ≤ ∑ i ∈ range (n+1), r i ^ 2 * v i :=
    sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hv i))
  refine le_trans (rpow_le_rpow ht hs hq) ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (mul_nonneg (hr n) (mul_nonneg (hr k) (hv k)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := mul_nonneg (hr n) (mul_nonneg (hr k) (hv k))
  rcases le_total (r k * v k) (r n) with h | h
  · refine le_trans ?_ (single_le_sum hf hn)
    refine le_trans (rpow_le_rpow hm (show r n * (r k * v k) ≤ r n ^ 2 by
      rw [sq]; exact mul_le_mul_of_nonneg_left h (hr n)) hq) ?_
    unfold f
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (single_le_sum hf hk)
    refine le_trans (rpow_le_rpow hm (show r n * (r k * v k) ≤ (r k * v k) ^ 2 by
      rw [sq]; exact mul_le_mul_of_nonneg_right h (mul_nonneg (hr k) (hv k))) hq) ?_
    unfold f
    rw [mul_pow, Real.mul_rpow (sq_nonneg _) (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

#print axioms geometric
#print axioms path
#print axioms stopped
end StoppedPath
