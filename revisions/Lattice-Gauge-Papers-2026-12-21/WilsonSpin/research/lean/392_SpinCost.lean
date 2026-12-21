import «02_TorusTests»
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Finset
noncomputable section
namespace SpinCost

-- The local Casimir change for multiplying a degree n by a fundamental.
theorem slope {s : ℝ} (n : ℝ) (sgn : s^2=1) :
    (3+n*(n+2)-(n+s)*(n+s+2))/2 = 1-s*(n+1) := by
  nlinarith

theorem endpoints {i j k : ℝ} (hj : i ≤ j)
    (lo : j-i ≤ k) (up : k ≤ i+j) :
    -i*(j+2) ≤ (k*(k+2)-i*(i+2)-j*(j+2))/2 ∧
    (k*(k+2)-i*(i+2)-j*(j+2))/2 ≤ i*j := by
  constructor
  · nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hj) lo]
  · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ k) up]

-- A linear majorant valid for any mixture of angular momentum corners.
theorem mixture {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (p : κ → ℝ) (a : ι → ℝ) (B : κ → ι → ℝ) (u : ℝ)
    (hp : ∀ k ∈ K, 0 ≤ p k) (hs : ∑ k ∈ K, p k = 1)
    (h : ∀ k ∈ K, ∑ i ∈ I, a i * B k i ≤ u) :
    ∑ i ∈ I, a i * (∑ k ∈ K, p k * B k i) ≤ u := by
  calc
    _ = ∑ k ∈ K, p k * (∑ i ∈ I, a i * B k i) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ k ∈ K, p k * u := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (h k hk) (hp k hk)
    _ = u := by rw [← sum_mul, hs, one_mul]

-- The rational certificate supplies the upper bound on the right.
theorem witness {ι : Type*} (I : Finset ι) (a y z : ι → ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hz : ∀ i ∈ I, 0 < z i)
    {c : ℝ} (hc : 0 ≤ c)
    (cert : (∑ i ∈ I, a i * z i) * (∑ i ∈ I, a i * y i ^ 2 / z i) ≤ c^2) :
    ∑ i ∈ I, a i * y i ≤ c := by
  let f := fun i => √(a i * z i)
  let g := fun i => f i * y i / z i
  have H (i) (hi : i ∈ I) : f i ^ 2 = a i * z i :=
    Real.sq_sqrt (mul_nonneg (ha i hi) (hz i hi).le)
  have A : (∑ i ∈ I, f i * g i) = ∑ i ∈ I, a i * y i := by
    refine sum_congr rfl fun i hi => ?_
    have h := (hz i hi).ne'
    dsimp [g]
    field_simp
    linear_combination y i * H i hi
  have D : (∑ i ∈ I, g i ^ 2) = ∑ i ∈ I, a i * y i ^ 2 / z i := by
    refine sum_congr rfl fun i hi => ?_
    have h := (hz i hi).ne'
    dsimp [g]
    rw [div_pow,mul_pow,H i hi]
    field_simp
  have T := Finset.sum_mul_sq_le_sq_mul_sq I f g
  rw [A,D,sum_congr rfl H] at T
  nlinarith

theorem tail {N : ℝ} (h : 483 ≤ N) :
    16*(N+20)*7^6 * 25^2 ≤ N^2*5^6 * 13^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ N by linarith)]

end SpinCost
#print axioms SpinCost.slope
#print axioms SpinCost.endpoints
#print axioms SpinCost.mixture
#print axioms SpinCost.witness
#print axioms SpinCost.tail