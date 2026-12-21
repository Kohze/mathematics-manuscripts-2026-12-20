import TransportAudit.ThetaFractions
import TransportAudit.ThetaLarge

/-! Leading asymptotics at zero and infinity for the infinite quotients. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

theorem smallT : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t^2 ≤ 3/4 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with t ht
  exact ⟨ht.1, by nlinarith [ht.1,ht.2]⟩

theorem limitOdd : Tendsto (fun t => L₁ (t^2)/t) (𝓝[>] 0) (𝓝 cc) := by
  have hl : ContinuousAt (fun t : ℝ => cc*(1-t/80)) 0 := by fun_prop
  have hu : ContinuousAt (fun t : ℝ => cc/(1-cc*t)) 0 := by fun_prop (disch := norm_num)
  have he : Tendsto (fun t : ℝ => cc*(1-t/80)) (𝓝[>] 0) (𝓝 cc) := by
    simpa using hl.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have hf : Tendsto (fun t : ℝ => cc/(1-cc*t)) (𝓝[>] 0) (𝓝 cc) := by
    simpa using hu.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply he.squeeze' hf
  · filter_upwards [smallT] with t ht
    rw [le_div_iff₀ ht.1]
    linarith [boundOddLow ht.1 ht.2]
  · filter_upwards [smallT] with t ht
    rw [div_le_iff₀ ht.1, div_mul_eq_mul_div]
    exact boundOdd ht.1 ht.2

theorem limitFull : Tendsto (fun t => L₂ (t^2)/t) (𝓝[>] 0) (𝓝 bb) := by
  let l := fun t : ℝ => bb*(1-aa*t)/(1-2*bb*t+aa*bb*t^2)
  let u := fun t : ℝ => bb*(1+t/1000-aa*t)/(1-2*bb*(1+t/1000)*t+aa*bb*t^2)
  have hl : ContinuousAt l 0 := by unfold l; fun_prop (disch := norm_num)
  have hu : ContinuousAt u 0 := by unfold u; fun_prop (disch := norm_num)
  have he : Tendsto l (𝓝[>] 0) (𝓝 bb) := by
    simpa [l] using hl.continuousWithinAt (s:=Ioi 0) |>.tendsto
  have hf : Tendsto u (𝓝[>] 0) (𝓝 bb) := by
    simpa [u] using hu.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply he.squeeze' hf
  · filter_upwards [smallT] with t ht
    unfold l
    rw [le_div_iff₀ ht.1, div_mul_eq_mul_div, mul_right_comm bb _ t]
    exact boundFullLow ht.1 ht.2
  · filter_upwards [smallT] with t ht
    unfold u
    rw [div_le_iff₀ ht.1, div_mul_eq_mul_div, mul_right_comm bb _ t]
    exact boundFullHigh ht.1 ht.2

theorem infinityFull : Tendsto (fun x => L₂ x / x) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-(3*x))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3)))
  have ht : Tendsto (fun x : ℝ => 1 / (1 - exp (-(3*x)))) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x:=(1:ℝ))).div
      ((tendsto_const_nhds (x:=(1:ℝ))).sub he) (by norm_num)
    rw [sub_zero, div_one] at hu
    exact hu
  apply (tendsto_const_nhds (x:=(1:ℝ))).squeeze' ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (one_le_div hx).mpr (L₂ge hx)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hh := firstS (h:=1) (by decide) hx
    have hu := Ttail hx
    have hm : 0 < 1-exp (-(3*x)) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
    unfold L₂
    rw [div_le_iff₀ hx, div_le_iff₀ (Spos (by decide) hx.le)]
    rw [le_div_iff₀ hm] at hu
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_right (hu.trans hh) hx.le]

end TransportAudit.Theta
