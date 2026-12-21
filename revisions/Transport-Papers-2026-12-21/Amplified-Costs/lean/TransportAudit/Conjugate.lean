import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compact localization for the quadratic response. A merely linear
large-argument bound suffices at the first power. -/
noncomputable section
namespace TransportAudit.Conjugate
open Filter Topology Set

def dual (F : ℝ → ℝ) (l : ℝ) :=
  sSup (Set.range (fun w : ℝ => 2*l*w-F w))

def LocalExpansion (F : ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w : ℝ, |w| ≤ M → |F t w - r*w^2| ≤ ε

structure Growth (F : ℝ → ℝ) (b c t : ℝ) : Prop where
  center : F 0 = 0
  cost : ∀ w, c*w^2/(b+√t*|w|) ≤ F w

variable {b c t l L r : ℝ} {F : ℝ → ℝ}

theorem escape (hb : 0 < b) (hc : 0 < c)
    (ht : 4*L*√t ≤ c) (hl : |l| ≤ L) (g : Growth F b c t)
    {w : ℝ} (hw : 4*L*b/c ≤ |w|) : 2*l*w - F w ≤ 0 := by
  have hw' := (div_le_iff₀ hc).mp hw
  have h : 2*l*w ≤ 2*L*|w| := by
    have := (abs_le.mp (show |l*w| ≤ L*|w| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hl (abs_nonneg _))).2
    linarith
  apply sub_nonpos.mpr
  refine h.trans (le_trans ?_ (g.cost w))
  apply (le_div_iff₀ (by positivity)).mpr
  have a := mul_le_mul_of_nonneg_right hw' (abs_nonneg w)
  have d := mul_le_mul_of_nonneg_right ht (sq_nonneg |w|)
  rw [← sq_abs w]
  linarith

theorem upper (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (ht : 4*L*√t ≤ c) (hl : |l| ≤ L) (g : Growth F b c t)
    (w : ℝ) : 2*l*w-F w ≤ 8*L^2/c*b := by
  by_cases hw : 4*L*b/c ≤ |w|
  · exact (escape hb hc ht hl g hw).trans (by positivity)
  have hh : |l*w| ≤ L * (4*L*b/c) := by
    rw [abs_mul]
    exact mul_le_mul hl (not_le.mp hw).le (abs_nonneg w) hL.le
  have hn : 0 ≤ F w := le_trans (by positivity) (g.cost w)
  calc
    _ ≤ 2*(L*(4*L*b/c)) := by linarith [(abs_le.mp hh).2]
    _ = _ := by ring

theorem control (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (ht : 4*L*√t ≤ c) (hl : |l| ≤ L) (g : Growth F b c t) :
    (∀ w, 2*l*w-F w ≤ dual F l) ∧ ‖dual F l‖ ≤ 8*L^2/c*b := by
  have h : ∀ z ∈ Set.range (fun w => 2*l*w-F w), z ≤ 8*L^2/c*b := by
    rintro z ⟨w,rfl⟩
    exact upper hb hc hL ht hl g w
  have hu : ∀ w, 2*l*w-F w ≤ dual F l :=
    fun w => le_csSup ⟨_,h⟩ (Set.mem_range_self w)
  refine ⟨hu, ?_⟩
  have hn : 0 ≤ dual F l := by simpa [g.center] using hu 0
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact csSup_le (Set.range_nonempty _) h

theorem parabola (hr : 0 < r) (l w : ℝ) : 2*l*w-r*w^2 ≤ l^2/r := by
  apply (le_div_iff₀ hr).mpr
  nlinarith [sq_nonneg (l-r*w)]

theorem small_time (hc : 0 < c) (L : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 4*L*√t ≤ c := by
  have h : Tendsto (fun t => 4*L*√t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h' : Continuous (fun t : ℝ => 4*L*√t) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (h'.tendsto 0)
  filter_upwards [h.eventually (gt_mem_nhds hc)] with t ht
  exact ht.le

theorem limit {P : ℝ → ℝ → ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (g : ∀ᶠ t in 𝓝[>] (0:ℝ), Growth (P t) b c t)
    (e : LocalExpansion P r) (l : ℝ) :
    Tendsto (fun t => dual (P t) l) (𝓝[>] 0) (𝓝 (l^2/r)) := by
  let L := |l|+1
  have hL : 0 < L := by unfold L; positivity
  have hl : |l| ≤ L := by unfold L; linarith
  let M := 4*L*b/c+|l/r|
  have hm : 0 < M := by unfold M; positivity
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [g, small_time hc L, e M hm (ε/2) (by positivity)] with t gt ht et
  have hen : dual (P t) l ≤ l^2/r + ε/2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w,rfl⟩
    by_cases hw : 4*L*b/c ≤ |w|
    · exact (escape hb hc ht hl gt hw).trans (by positivity)
    have hmw : |w| ≤ M := (not_le.mp hw).le.trans (le_add_of_nonneg_right (abs_nonneg _))
    linarith [(abs_le.mp (et w hmw)).1, parabola hr l w]
  have low := (control hb hc hL ht hl gt).1 (l/r)
  have hopt : 2*l*(l/r)-r*(l/r)^2 = l^2/r := by field_simp; ring
  have hmw : |l/r| ≤ M := le_add_of_nonneg_left (by positivity)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp (et (l/r) hmw)).2], by linarith⟩

end TransportAudit.Conjugate
