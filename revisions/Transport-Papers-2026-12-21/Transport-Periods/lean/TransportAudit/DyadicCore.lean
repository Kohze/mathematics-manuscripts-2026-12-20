import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! Ultrametric comparisons for the moment obstruction.
The norm of 2 may be any number strictly between zero and one. -/

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma subMax (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

lemma closeNorm {x y : K} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have he := norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at he

omit [IsUltrametricDist K] in
lemma normOfUnit {x : K} (h : ‖x‖ = 1) : x ≠ 0 :=
  norm_pos_iff.mp (by rw [h]; exact zero_lt_one)

omit [IsUltrametricDist K] in
lemma twoSquare {x : K} (h : ‖x ^ 2‖ = 1) : ‖x‖ = 1 := by
  rw [norm_pow] at h
  nlinarith [norm_nonneg x]

lemma addBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r := (norm_add_le_max x y).trans (max_le hx hy)

lemma addStrict {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x+y‖ < r := (norm_add_le_max x y).trans_lt (max_lt hx hy)

lemma subBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x-y‖ ≤ r := (subMax x y).trans (max_le hx hy)

lemma subStrict {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x-y‖ < r := (subMax x y).trans_lt (max_lt hx hy)

lemma largePlus {x y : K} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  rw [norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma largeMinus {x y : K} (h : ‖y‖ < ‖x‖) : ‖x-y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact largePlus (by simpa only [norm_neg] using h)

lemma normThree (h : ‖(2:K)‖ < 1) : ‖(3:K)‖ = 1 := by
  rw [show (3:K) = 1+2 by ring, largePlus (by simpa using h), norm_one]

lemma normFour (K : Type*) [NormedField K] [IsUltrametricDist K] : ‖(4:K)‖ ≤ ‖(2:K)‖ := by
  rw [show (4:K) = 2+2 by ring]
  exact addBound le_rfl le_rfl

omit [IsUltrametricDist K] in
lemma prodBound {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

omit [IsUltrametricDist K] in
lemma mulBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hx

omit [IsUltrametricDist K] in
lemma smallMul {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

lemma sumBound {f : Fin 4 → K} {r : ℝ} (h : ∀ i, ‖f i‖ ≤ r) :
    ‖∑ i, f i‖ ≤ r := by
  rw [Fin.sum_univ_four]
  exact addBound (addBound (addBound (h 0) (h 1)) (h 2)) (h 3)

lemma sumStrict {f : Fin 4 → K} {r : ℝ} (h : ∀ i, ‖f i‖ < r) :
    ‖∑ i, f i‖ < r := by
  rw [Fin.sum_univ_four]
  exact addStrict (addStrict (addStrict (h 0) (h 1)) (h 2)) (h 3)

lemma unitPerturb {x y : K} (hy : ‖y‖ = 1) (h : ‖x-y‖ < 1) : ‖x‖ = 1 :=
  (closeNorm (by simpa only [hy] using h : ‖x-y‖ < ‖y‖)).trans hy

lemma sumSquares {f : Fin 4 → K} (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∑ i, f i)^2 - (∑ i, (f i)^2)‖ ≤ ‖(2:K)‖ := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have he : (f 0+f 1+f 2+f 3)^2 - (f 0^2+f 1^2+f 2^2+f 3^2) =
      2*(f 0*f 1 + f 0*f 2 + f 0*f 3 + f 1*f 2 + f 1*f 3 + f 2*f 3) := by ring
  rw [he]
  refine mulBound le_rfl ?_
  repeat' first | apply addBound | exact prodBound (h _) (h _)

end TransportAudit.Dyadic
