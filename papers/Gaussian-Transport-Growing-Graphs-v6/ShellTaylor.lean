import LocalShell
import Mathlib.Analysis.Calculus.Taylor
open Finset Set
noncomputable section
namespace ShellTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameterize a shift along a unit time interval. -/
def residual (f : ℝ → E) (n : ℕ) :=
  f 1 - taylorWithinEval f n (Icc 0 1) 0 1

def Regular (f : ℝ → E) (n : ℕ) (C t : ℝ) : Prop :=
  (∀ j : ℕ, j ≤ n → ContDiffOn ℝ (j + 1) f (Icc 0 1)) ∧
  (∀ j : ℕ, j ≤ n + 1 → ∀ y ∈ Icc (0:ℝ) 1,
    ‖iteratedDerivWithin j f (Icc 0 1) y‖ ≤ C * t ^ j)

theorem high (f : ℝ → E) (n : ℕ) (C t : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : Regular f n C t) :
    ‖residual f n‖ ≤ C * t ^ (n+1) := by
  have hn : (1:ℝ) ≤ n.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos n)
  have he := taylor_mean_remainder_bound zero_le_one (h.1 n le_rfl)
    (right_mem_Icc.mpr zero_le_one) (h.2 (n+1) le_rfl)
  rw [sub_zero,one_pow,mul_one] at he
  exact he.trans (div_le_self (by positivity) hn)

theorem low (f : ℝ → E) (n : ℕ) (C t : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : Regular f n C t) :
    ‖residual f n‖ ≤ 2 * C * t ^ n := by
  cases n with
  | zero =>
    have hz : ∀ y ∈ Icc (0:ℝ) 1, ‖f y‖ ≤ C := by
      intro y hy
      simpa using h.2 0 (by omega) y hy
    rw [residual, taylor_within_zero_eval,pow_zero,mul_one,two_mul]
    exact norm_sub_le_of_le (hz 1 (right_mem_Icc.mpr zero_le_one))
      (hz 0 (left_mem_Icc.mpr zero_le_one))
  | succ n =>
    have hr : Regular f n C t :=
      ⟨fun j hj => h.1 j (by omega),fun j hj => h.2 j (by omega)⟩
    have old := high f n C t hc ht hr
    have he := h.2 (n+1) (by omega) 0 (left_mem_Icc.mpr zero_le_one)
    have hn : (1:ℝ) ≤ n.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos n)
    have hden : (1:ℝ) ≤ (n + 1 : ℝ) * n.factorial :=
      one_le_mul_of_one_le_of_one_le (by simp) hn
    rw [residual,taylorWithinEval_succ,← sub_sub,sub_zero,one_pow,mul_one]
    rw [two_mul,add_mul C C]
    unfold residual at old
    apply norm_sub_le_of_le old
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hden)).trans he

theorem both (f : ℝ → E) (n : ℕ) (C t : ℝ) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : Regular f n C t) :
    ‖residual f n‖ ≤ 2 * C * min (t ^ (n+1)) (t ^ n) := by
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * C)]
  exact le_min ((high f n C t hc ht h).trans (mul_le_mul_of_nonneg_right
    (by linarith) (pow_nonneg ht _))) (low f n C t hc ht h)

theorem fractional (S : LocalShell.Scales) (F : Finset ℕ) (f : ℕ → ℝ → E)
    (n : ℕ) (r C A : ℝ) (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (h : ∀ i ∈ F, Regular (f i) n C (S.s i * A)) :
    (∑ i ∈ F, ‖residual (f i) n‖ / S.s i ^ r) ≤
      2 * C * (A ^ r * (LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (LocalShell.fractional S F A r ha n hl hr) (by positivity : 0 ≤ 2 * C))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (both _ _ _ _ hc (mul_nonneg (S.pos i).le ha) (h i hi))
    (Real.rpow_nonneg (S.pos i).le _)

#print axioms high
#print axioms low
#print axioms both
#print axioms fractional
end ShellTaylor
