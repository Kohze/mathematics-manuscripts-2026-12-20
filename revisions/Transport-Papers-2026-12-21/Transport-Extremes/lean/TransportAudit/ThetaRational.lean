import TransportAudit.ThetaEnvelope

/-! Rational enclosures and the two strict margins in the small-argument comparison. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

theorem rootPiInterval : 1.7724 < √π ∧ √π < 1.7725 := by
  constructor <;> nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π, pi_gt_d4, pi_lt_d4]

theorem rootTwoInterval : 1.4142 < √(2:ℝ) ∧ √(2:ℝ) < 1.4143 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]

theorem rrInterval : 0 < rr ∧ rr ≤ 3/4 := by
  unfold rr
  constructor <;> linarith [rootTwoInterval]

theorem aaInterval : 0.564 < aa ∧ aa < 0.565 := by
  unfold aa
  have hp := Real.sqrt_pos.mpr pi_pos
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith [rootPiInterval]

theorem bbInterval : 0.538 < bb ∧ bb < 0.539 := by
  unfold bb
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith [rootPiInterval, pi_gt_d4, pi_lt_d4, pi_pos]

theorem ccInterval : 0.507 < cc ∧ cc < 0.509 := by
  unfold cc jj rr
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have he := mul_lt_mul_of_pos_left rootPiInterval.left
    (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  have hl := mul_lt_mul_of_pos_left rootPiInterval.right
    (sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  constructor <;> nlinarith [he, hl, rootTwoInterval, pi_gt_d4, pi_lt_d4, pi_pos]

theorem jScaled : jj (3/4) = bb := by
  unfold jj bb
  ring

theorem aaPos : 0 < aa := by linarith [aaInterval]
theorem bbPos : 0 < bb := by linarith [bbInterval]
theorem ccPos : 0 < cc := by linarith [ccInterval]

variable {t : ℝ}

theorem firstMargin (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    0 < bb-cc-bb*(aa-cc)*t := by
  have he : bb*(aa-cc)*t ≤ 0.539*(0.565-0.507)*(87/100) := by
    have := bbPos
    have ha : 0 < aa-cc := by linarith [aaInterval,ccInterval]
    have hb := tbound ht2
    gcongr <;> linarith [bbInterval, aaInterval, ccInterval]
  linarith [bbInterval,ccInterval]

theorem secondMargin (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    0 < t*(aa-bb*(1-t/80)*(1+t/1000))-t/80-t/1000 := by
  have he : bb*(1-t/80)*(1+t/1000) ≤ 0.539*1*(1+0.87/1000) := by
    have hb := tbound ht2
    have ha : 0 < 1-t/80 := by linarith
    have := bbPos
    gcongr <;> linarith [bbInterval]
  have hl : 0.02 < aa-bb*(1-t/80)*(1+t/1000) := by linarith [aaInterval]
  linarith [mul_lt_mul_of_pos_left hl ht]

theorem denomPos (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    0 < 1-2*bb*(1+t/1000)*t+aa*bb*t^2 := by
  have he : 2*bb*(1+t/1000)*t ≤ 2*0.539*(1+0.87/1000)*0.87 := by
    have hb := tbound ht2
    have := bbPos
    gcongr <;> linarith [bbInterval]
  have := bbPos
  have := aaPos
  linarith [show 0 < aa*bb*t^2 by positivity]

end TransportAudit.Theta
