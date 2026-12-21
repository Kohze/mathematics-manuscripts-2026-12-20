import «02_TorusTests»
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Finset
noncomputable section
namespace SpinTransfer

theorem incidence {ι κ : Type*} (I : Finset ι) (P : Finset κ)
    (a : ι → ℝ) (touch : ι → κ → ℝ)
    (h : ∀ i ∈ I, ∑ p ∈ P, touch i p ≤ 6*a i) :
    ∑ p ∈ P, ∑ i ∈ I, touch i p ≤ 6*∑ i ∈ I, a i := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum h

theorem row {ι : Type*} (P : Finset ι) (b c : ι → ℝ) (weight : ℝ)
    {A : ℝ} (pos : 0 < A) (cost : ∀ p ∈ P, b p ≤ weight*c p)
    (inc : ∑ p ∈ P, c p ≤ 6*A) (hw : 0 ≤ weight) :
    (∑ p ∈ P, b p)/A ≤ 6*weight := by
  rw [div_le_iff₀ pos]
  have H := sum_le_sum cost
  rw [← mul_sum] at H
  linarith [mul_le_mul_of_nonneg_left inc hw]

theorem series {z q : ℝ} (norm : ℕ → ℝ) (bound : norm 0 ≤ z)
    (pos : 0 ≤ q) (contract : ∀ n, norm (n+1) ≤ q * norm n) (n : ℕ) :
    norm n ≤ z*q^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ]
    linarith [contract n,mul_le_mul_of_nonneg_left ih pos]

theorem four {ι : Type*} (I : Finset ι) (deg : ι → ℕ)
    (small : ∑ i ∈ I, deg i < 4*I.card) : ∃ i ∈ I, deg i < 4 := by
  by_contra! h
  have H := sum_le_sum h
  simp at H
  omega

theorem rate {r q c C : ℝ} (hc : 0 < c) (hq : 0 < q)
    (h : ∀ d : ℕ, 1 ≤ d → c*r^d ≤ C*q^(4*d)) : r ≤ q^4 := by
  by_contra! g
  have A : 1 < r/q^4 := (one_lt_div (by positivity)).mpr g
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/c) A
  have B : C/c < (r/q^4)^(n+1) := by
    rw [pow_succ]
    have H := mul_lt_mul_of_pos_left A (pow_pos (show 0 < r/q^4 by linarith) n)
    linarith
  rw [div_pow, ← pow_mul, div_lt_div_iff₀ hc (by positivity)] at B
  linarith [h (n+1) (by omega)]

theorem langevin {ev q d m : ℝ} (small : q < 1) (positive : 0 < m)
    (base : 3*m ≤ d) (grad : (1-q)*d ≤ ev*m) :
    3*(1-q) ≤ ev := by
  apply le_of_mul_le_mul_right _ positive
  nlinarith
end SpinTransfer
#print axioms SpinTransfer.incidence
#print axioms SpinTransfer.row
#print axioms SpinTransfer.series
#print axioms SpinTransfer.four
#print axioms SpinTransfer.rate
#print axioms SpinTransfer.langevin