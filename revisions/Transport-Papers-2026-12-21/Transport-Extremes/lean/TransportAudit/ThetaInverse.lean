import TransportAudit.NineEighths

/-! Positive solutions of the two record equations at arbitrary positive level. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

structure LevelFunction (F : ℝ → ℝ) : Prop where
  cont : ContinuousOn F (Ioi 0)
  mono : StrictMonoOn F (Ioi 0)
  ge : ∀ {s}, 0 < s → s ≤ F s
  small : ∀ {s}, 0 < s → s ≤ 1/4 → F (s^2) ≤ 2*s

variable {F : ℝ → ℝ} {a : ℝ}

theorem evenSmall {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) : L₂ (s^2) ≤ 2*s := by
  have hh : s^2 ≤ 3/4 := by nlinarith
  apply (boundFullHigh hs hh).trans
  rw [div_le_iff₀ (denomPos hs hh)]
  have he : bb * (1+s/1000-aa*s) ≤ 0.539*1.001 := by
    have h1 : 1+s/1000-aa*s ≤ 1.001 := by linarith [mul_pos aaPos hs]
    exact mul_le_mul bbInterval.2.le h1 (by linarith [mul_le_mul aaInterval.2.le hs' hs.le (by norm_num)]) (by norm_num)
  have hc : 2*bb*(1+s/1000)*s ≤ 2*0.539*1.001*(1/4) := by
    have := bbPos
    gcongr <;> linarith [bbInterval]
  have hd : 0 ≤ aa*bb*s^2 := mul_nonneg (mul_pos aaPos bbPos).le (sq_nonneg _)
  have ha : bb*(1+s/1000-aa*s) ≤ 2*(1-2*bb*(1+s/1000)*s+aa*bb*s^2) := by linarith
  linarith [mul_le_mul_of_nonneg_left ha hs.le]

theorem fullLevel : LevelFunction L₂ where
  cont := fun _ hx => (qderiv (h:=1) (by decide) (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  mono := L₂strict
  ge := L₂ge
  small := evenSmall

theorem oddLevel : LevelFunction L₁ where
  cont := by
    intro x hx
    have he : L₁ = fun t => 2 * quotient 2 (t/2) := by funext t; unfold L₁ quotient; ring
    rw [he]
    have hc := (qderiv (h:=2) (by decide) (half_pos (mem_Ioi.mp hx))).continuousAt
    have hd : ContinuousAt (fun u : ℝ => u/2) x := by fun_prop
    have hl := hc.comp (f := fun u : ℝ => u/2) hd
    exact (continuousAt_const.mul hl).continuousWithinAt
  mono := L₁strict
  ge := L₁ge
  small := fun hs hx => (quotientComparison (pow_pos hs 2)).1.le.trans (evenSmall hs hx)

theorem rootExists (h : LevelFunction F) (ha : 0 < a) :
    ∃! x, 0 < x ∧ F x = a := by
  let t : ℝ := min (a/2) (1/4)
  have ht : 0 < t := by unfold t; positivity
  have ha' : t ≤ a/2 := min_le_left _ _
  have hb : t ≤ 1/4 := min_le_right _ _
  have ht' : 0 < t^2 := pow_pos ht 2
  have hl : t^2 ≤ a := by nlinarith
  have hc : ContinuousOn F (Icc (t^2) a) := h.cont.mono (fun _ hx => ht'.trans_le hx.1)
  have hh : a ∈ Icc (F (t^2)) (F a) :=
    ⟨(h.small ht hb).trans (by linarith), h.ge ha⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl hc hh
  have hp := ht'.trans_le hx.1
  refine ⟨x,⟨hp,he⟩,?_⟩
  intro y hy
  exact h.mono.injOn hy.1 hp (hy.2.trans he.symm)

open scoped Classical in
def rt (F : ℝ → ℝ) (a : ℝ) : ℝ :=
  if h : ∃ x, 0 < x ∧ F x = a then Classical.choose h else 0

theorem rootSpec (h : LevelFunction F) (ha : 0 < a) : 0 < rt F a ∧ F (rt F a) = a := by
  unfold rt
  rw [dite_eq_left (rootExists h ha).exists]
  exact Classical.choose_spec (rootExists h ha).exists

theorem recordRatio (ha : 0 < a) :
    1 < rt L₁ a / rt L₂ a ∧ rt L₁ a / rt L₂ a < 9/8 := by
  obtain ⟨hx,he⟩ := rootSpec oddLevel ha
  obtain ⟨hy,hf⟩ := rootSpec fullLevel ha
  exact nineEighths hx hy (he.trans hf.symm)

theorem rtZero (h : LevelFunction F) : Tendsto (rt F) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  rw [tendsto_nhdsWithin_iff]
  constructor
  · apply (tendsto_const_nhds (x:=(0:ℝ))).squeeze' (tendsto_id.mono_left nhdsWithin_le_nhds)
    · exact hp.mono fun _ hx => (rootSpec h hx).1.le
    · exact hp.mono fun _ hx => (h.ge (rootSpec h hx).1).trans_eq (rootSpec h hx).2
  · exact hp.mono fun _ hx => (rootSpec h hx).1

theorem rtInfinity (h : LevelFunction F) : Tendsto (rt F) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (F b)] with a ha hb
  obtain ⟨hp, he⟩ := rootSpec h ha
  by_cases h0 : 0 < b
  · rw [← he] at hb
    exact ((h.mono.lt_iff_lt h0 hp).mp hb).le
  · linarith

end TransportAudit.Theta
