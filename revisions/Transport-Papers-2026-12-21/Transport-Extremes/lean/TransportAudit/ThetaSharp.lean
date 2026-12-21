import TransportAudit.ThetaInverse
import TransportAudit.ThetaLimits

/-! Sharpness at both ends for the ratio of the unique positive solutions. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

theorem sqrtRight : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto Real.sqrt (𝓝 0) (𝓝 (√(0:ℝ))) := continuous_sqrt.continuousAt
    rw [sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact sqrt_pos.mpr hx

theorem limitAtRoot {F : ℝ → ℝ} (h : LevelFunction F) {c : ℝ}
    (hc : Tendsto (fun t => F (t^2)/t) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun a => a/√(rt F a)) (𝓝[>] 0) (𝓝 c) := by
  apply (hc.comp (sqrtRight.comp (rtZero h))).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨hp,he⟩ := rootSpec h (mem_Ioi.mp ha)
  simp only [Function.comp_apply, sq_sqrt hp.le, he]

theorem constantSquare : (bb/cc)^2 = 9/8 := by
  unfold bb cc jj rr
  have hp := Real.sqrt_pos.mpr pi_pos
  field_simp
  norm_num [sq_sqrt]

theorem upperSharp : Tendsto (fun a => rt L₁ a / rt L₂ a) (𝓝[>] 0) (𝓝 (9/8)) := by
  have hc := (limitAtRoot fullLevel limitFull).div (limitAtRoot oddLevel limitOdd) ccPos.ne'
  rw [← constantSquare]
  apply (hc.pow 2).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hh := mem_Ioi.mp ha
  have hl := (rootSpec oddLevel hh).1
  have hu := (rootSpec fullLevel hh).1
  simp only [Pi.div_apply]
  rw [div_pow, div_pow, div_pow, sq_sqrt hu.le, sq_sqrt hl.le]
  field_simp

theorem infinityOdd : Tendsto (fun x => L₁ x/x) atTop (𝓝 1) := by
  apply (tendsto_const_nhds (x:=(1:ℝ))).squeeze' infinityFull
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (one_le_div hx).mpr (L₁ge hx)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right (quotientComparison hx).1.le hx.le

theorem lowerSharp : Tendsto (fun a => rt L₁ a / rt L₂ a) atTop (𝓝 1) := by
  have hc := (infinityFull.comp (rtInfinity fullLevel)).div
    (infinityOdd.comp (rtInfinity oddLevel)) one_ne_zero
  rw [div_one] at hc
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  obtain ⟨hp,he⟩ := rootSpec oddLevel ha
  obtain ⟨ht,hf⟩ := rootSpec fullLevel ha
  simp only [Pi.div_apply, Function.comp_apply, he, hf]
  field_simp

end TransportAudit.Theta
