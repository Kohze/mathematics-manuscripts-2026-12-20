import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recovering individual atoms from moments, including at a dense set of heights.
    The filters (1 - (x-c)^2)^n need no isolation of c. -/
noncomputable section
namespace TransportAudit.Spectrum
open Filter Topology

def bump (c x : ℝ) := 1 - (x-c)^2

structure Data (ι : Type*) where
  z : ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  interval : ∀ i, z i ∈ Set.Icc (0:ℝ) 1
  total : Summable w
  inj : Function.Injective z

lemma bump_mem {c x : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    bump c x ∈ Set.Icc (0:ℝ) 1 := by
  unfold bump
  constructor
  · have h₁ : 0 ≤ 1 - (x-c) := by linarith [hc.1,hx.2]
    have h₂ : 0 ≤ 1 + (x-c) := by linarith [hc.2,hx.1]
    nlinarith [mul_nonneg h₁ h₂]
  · linarith [sq_nonneg (x-c)]

variable {ι κ : Type*}

def Data.term (A : Data ι) (c : ℝ) (n k : ℕ) (i : ι) :=
  A.w i * (A.z i)^k * bump c (A.z i)^n

def Data.moment (A : Data ι) (k : ℕ) := ∑' i, A.w i * (A.z i)^k

lemma Data.bound (A : Data ι) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) (i : ι) :
    ‖A.term c n k i‖ ≤ A.w i := by
  have hw := (A.pos i).le
  obtain ⟨hz,hz'⟩ := A.interval i
  obtain ⟨hb,hb'⟩ := bump_mem hc (A.interval i)
  unfold term
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb hb'))
    (mul_le_of_le_one_right hw (pow_le_one₀ hz hz'))

lemma Data.recursion (A : Data ι) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    (∑' i, A.term c (n+1) k i) =
      (1-c^2) * (∑' i, A.term c n k i) +
        2*c * (∑' i, A.term c n (k+1) i) - (∑' i, A.term c n (k+2) i) := by
  have hs (j : ℕ) : Summable (A.term c n j) :=
    A.total.of_norm_bounded (A.bound hc n j)
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((hs k).mul_left _)
    ((hs (k+1)).mul_left _), ← Summable.tsum_sub (Summable.add
    ((hs k).mul_left _) ((hs (k+1)).mul_left _)) (hs (k+2))]
  apply tsum_congr
  intro i
  unfold term bump
  ring

lemma lift_moments (A : Data ι) (B : Data κ) (h : ∀ k, A.moment k = B.moment k)
    {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    (∑' i, A.term c n k i) = ∑' j, B.term c n k j := by
  induction n generalizing k with
  | zero => simpa [Data.term, Data.moment] using h k
  | succ n ih => rw [A.recursion hc, B.recursion hc, ih k, ih (k+1), ih (k+2)]

lemma Data.isolate (A : Data ι) {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∑' i, A.term c n 0 i) atTop
      (𝓝 (∑' i, if A.z i = c then A.w i else 0)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun n i => A.term c n 0 i)
    A.total (fun i => ?_) (Eventually.of_forall (fun n => A.bound hc n 0))
  by_cases e : A.z i = c
  · simp [e,term,bump]
  · have hlt : bump c (A.z i) < 1 := by
      unfold bump
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
      (bump_mem hc (A.interval i)).1 hlt
    simpa [term,e] using h₀.const_mul (A.w i)

theorem identify (A : Data ι) (B : Data κ) (h : ∀ k, A.moment k = B.moment k) (i : ι) :
    ∃ j, B.z j = A.z i ∧ B.w j = A.w i := by
  have ha := A.isolate (A.interval i)
  have hb := B.isolate (A.interval i)
  simp_rw [lift_moments A B h (A.interval i) _ 0] at ha
  have eq := tendsto_nhds_unique hb ha
  rw [tsum_eq_single i (fun j hj => ite_eq_right (fun e => hj (A.inj e))), ite_eq_left rfl] at eq
  by_cases hex : ∃ j, B.z j = A.z i
  · obtain ⟨j,hj⟩ := hex
    refine ⟨j,hj,?_⟩
    rw [tsum_eq_single j (fun l hl => ite_eq_right (fun h₁ => hl (B.inj (h₁.trans hj.symm)))),
      ite_eq_left hj] at eq
    exact eq
  · have hh (j : κ) : B.z j ≠ A.z i := fun e => hex ⟨j,e⟩
    simp [hh] at eq
    exact ((A.pos i).ne eq).elim

end TransportAudit.Spectrum
