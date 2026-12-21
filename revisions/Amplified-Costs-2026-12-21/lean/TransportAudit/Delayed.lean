import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A smooth stop with memory. Values are in an arbitrary real normed space.
Step i, numbered from zero, goes from S i to S (i+1). The weight at that
step has seen tests only up to the prefix numbered i+1-k. -/
noncomputable section
namespace TransportAudit.Delayed
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def stopped (S : ℕ → E) (w : ℕ → ℝ) (n : ℕ) :=
  S 0 + ∑ i ∈ range n, w i • (S (i+1) - S i)

theorem step (S : ℕ → E) (w : ℕ → ℝ) (n : ℕ) :
    stopped S w (n+1) = stopped S w n + w n • (S (n+1) - S n) := by
  simp [stopped, sum_range_succ, add_assoc]

/-- The part no longer following the raw path is a subconvex combination
of prefixes that were still within reach of the stop. -/
lemma remainder (S : ℕ → E) (w : ℕ → ℝ) {B : ℝ} (hb : ‖S 0‖ ≤ B)
    (wn : ∀ i, 0 ≤ w i) (w0 : w 0 ≤ 1) (wd : ∀ i, w (i+1) ≤ w i)
    (safe : ∀ i, 0 < w i → ‖S (i+1)‖ ≤ B) (n : ℕ) :
    ‖stopped S w n - w n • S n‖ ≤ (1 - w n) * B := by
  induction n with
  | zero =>
    have h : stopped S w 0 - w 0 • S 0 = (1 - w 0) • S 0 := by
      simp [stopped, sub_smul]
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr w0)]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr w0)
  | succ n ih =>
    have e : stopped S w (n+1) - w (n+1) • S (n+1) =
        stopped S w n - w n • S n + (w n - w (n+1)) • S (n+1) := by
      rw [step]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (wd n))]
    have h : (w n - w (n+1)) * ‖S (n+1)‖ ≤ (w n - w (n+1)) * B := by
      rcases (wn n).eq_or_lt with hn | hn
      · have : w (n+1) = 0 := le_antisymm ((wd n).trans hn.ge) (wn _)
        simp [← hn, this]
      exact mul_le_mul_of_nonneg_left (safe n hn) (sub_nonneg.mpr (wd n))
    linarith

theorem convex_bound (S : ℕ → E) (w : ℕ → ℝ) {B : ℝ} (hb : ‖S 0‖ ≤ B)
    (wn : ∀ i, 0 ≤ w i) (w0 : w 0 ≤ 1) (wd : ∀ i, w (i+1) ≤ w i)
    (safe : ∀ i, 0 < w i → ‖S (i+1)‖ ≤ B) (n : ℕ) :
    ‖stopped S w n‖ ≤ B := by
  cases n with
  | zero => simpa [stopped] using hb
  | succ n =>
    have e : stopped S w (n+1) =
        stopped S w n - w n • S n + w n • S (n+1) := by
      rw [step]
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (wn n)]
    have h : w n * ‖S (n+1)‖ ≤ w n * B := by
      rcases (wn n).eq_or_lt with hn | hn
      · simp [← hn]
      exact mul_le_mul_of_nonneg_left (safe n hn) hn.le
    linarith [remainder S w hb wn w0 wd safe n]

def weight (k : ℕ) (χ : E → ℝ) (S : ℕ → E) (i : ℕ) :=
  ∏ l ∈ range (i+2-k), χ (S l)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma weight_nonneg {χ : E → ℝ} (hn : ∀ x, 0 ≤ χ x)
    (k : ℕ) (S : ℕ → E) (i : ℕ) : 0 ≤ weight k χ S i :=
  prod_nonneg (fun _ _ => hn _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma weight_le_one {χ : E → ℝ} (hn : ∀ x, 0 ≤ χ x) (hu : ∀ x, χ x ≤ 1)
    (k : ℕ) (S : ℕ → E) (i : ℕ) : weight k χ S i ≤ 1 :=
  prod_le_one₀ (fun _ _ => hn _) (fun _ _ => hu _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma weight_anti {χ : E → ℝ} (hn : ∀ x, 0 ≤ χ x) (hu : ∀ x, χ x ≤ 1)
    (k : ℕ) (S : ℕ → E) (i : ℕ) : weight k χ S (i+1) ≤ weight k χ S i := by
  by_cases h : k ≤ i+2
  · have e : i+1+2-k = i+2-k+1 := by omega
    unfold weight
    rw [e, prod_range_succ]
    exact mul_le_of_le_one_right (weight_nonneg hn k S i) (hu _)
  have e : i+1+2-k = i+2-k := by omega
  unfold weight
  rw [e]

omit [NormedSpace ℝ E] in
lemma grow (S : ℕ → E) {d : ℝ} (h : ∀ i, ‖S (i+1) - S i‖ ≤ d)
    (i j : ℕ) : ‖S (i+j)‖ ≤ ‖S i‖ + j * d := by
  induction j with
  | zero => simp
  | succ j ih =>
    have t := norm_le_norm_sub_add (S (i+j+1)) (S (i+j))
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith [h (i+j)]

/-- Pointwise Lipschitz budget for the stopped test, including overshoot. -/
theorem delayed_bound (S : ℕ → E) {R d : ℝ} (h0 : ‖S 0‖ ≤ R) (hd : 0 ≤ d)
    (h : ∀ i, ‖S (i+1) - S i‖ ≤ d) {χ : E → ℝ}
    (hn : ∀ x, 0 ≤ χ x) (hu : ∀ x, χ x ≤ 1) (hoff : ∀ x, R < ‖x‖ → χ x = 0)
    (k n : ℕ) : ‖stopped S (weight k χ S) n‖ ≤ R + k * d := by
  refine convex_bound S _ (by exact h0.trans (le_add_of_nonneg_right (by positivity)))
    (weight_nonneg hn k S) (weight_le_one hn hu k S 0) (weight_anti hn hu k S) ?_ n
  intro i hi
  by_cases big : k ≤ i+1
  · have ok : ‖S (i+1-k)‖ ≤ R := by
      by_contra! hbad
      have z : weight k χ S i = 0 := by
        apply prod_eq_zero (mem_range.mpr (show i+1-k < i+2-k by omega))
        exact hoff _ hbad
      linarith
    have t := grow S h (i+1-k) k
    rw [Nat.sub_add_cancel big] at t
    linarith
  have t := grow S h 0 (i+1)
  rw [zero_add] at t
  exact t.trans (add_le_add h0 (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge big) hd))

/-- No modification on paths staying on the plateau. -/
theorem plateau (S : ℕ → E) (χ : E → ℝ) (k n : ℕ)
    (hon : ∀ i ≤ n, χ (S i) = 1) :
    stopped S (weight k χ S) n = S n := by
  induction n with
  | zero => simp [stopped]
  | succ n ih =>
    have h : weight k χ S n = 1 := by
      apply prod_eq_one
      intro i hi
      have := mem_range.mp hi
      exact hon i (by omega)
    rw [step, h, ih (fun i hi => hon i (by omega)), one_smul]
    abel

end TransportAudit.Delayed
