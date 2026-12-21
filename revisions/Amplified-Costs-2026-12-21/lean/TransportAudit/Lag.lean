import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bound uniform in the number of waves in a row. Coefficients are extended
by zero. The inequality for the delayed tail also works for summable kernels
that need not be geometric. -/
noncomputable section
namespace TransportAudit.Lag
open Filter Finset Topology

lemma shifted (c : ℕ → ℝ) (hc : ∀ n, ∑ i ∈ range n, (c i)^2 ≤ 1) (r n : ℕ) :
    ∑ i ∈ range n, (c (r+i))^2 ≤ 1 := by
  have ha := hc (r+n)
  rw [sum_range_add] at ha
  have hn : 0 ≤ ∑ i ∈ range r, (c i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

lemma diagonal (c : ℕ → ℝ) (hc : ∀ n, ∑ i ∈ range n, (c i)^2 ≤ 1) (r n : ℕ) :
    ∑ i ∈ range n, c i * c (r+i) ≤ 1 := by
  have h : ∑ i ∈ range n, c i * c (r+i) ≤
      ∑ i ∈ range n, ((c i)^2 + (c (r+i))^2) / 2 := by
    refine sum_le_sum (fun i _ => ?_)
    nlinarith [sq_nonneg (c i - c (r+i))]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib] at h
  linarith [hc n, shifted c hc r n]

def lagSum (g c : ℕ → ℝ) (k n : ℕ) :=
  ∑ r ∈ range n, g (r+k) * ∑ i ∈ range n, c i * c (r+k+i)

theorem tail (g c : ℕ → ℝ) (hg : Summable g) (pos : ∀ i, 0 ≤ g i)
    (hc : ∀ n, ∑ i ∈ range n, (c i)^2 ≤ 1) (k n : ℕ) :
    lagSum g c k n ≤ ∑' r, g (r+k) := by
  have h : Summable (fun r => g (r+k)) := (summable_nat_add_iff k).mpr hg
  refine le_trans ?_ (h.sum_le_tsum (range n) (fun r _ => pos _))
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (pos _) (diagonal c hc (i+k) n)

def geometricKernel (a : ℝ) (r : ℕ) := ((r : ℝ)+1) * a^r

lemma geometric_summable {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) :
    Summable (geometricKernel a) := by
  have hh : ‖a‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg ha] using hlt
  unfold geometricKernel
  simpa [add_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 hh).add (summable_geometric_of_norm_lt_one hh)

/-- The row length is unrestricted. A single delay works for every row. -/
theorem uniform_tail {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (c : ℕ → ℝ) (_ : ∀ n, ∑ i ∈ range n, (c i)^2 ≤ 1) (n : ℕ),
      lagSum (geometricKernel a) c k n < ε := by
  filter_upwards [(tendsto_sum_nat_add (geometricKernel a)).eventually (gt_mem_nhds hε)]
    with k hk
  intro c hc n
  exact lt_of_le_of_lt (tail _ c (geometric_summable ha hlt)
    (fun i => by unfold geometricKernel; positivity) hc k n) hk

end TransportAudit.Lag
