import TransportAudit.ThetaIntegral
import TransportAudit.ThetaRational

/-! Bounds for the original series quotients. The substitutions use t squared. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {t r : ℝ}

theorem evenXY (t : ℝ) : L₂ (t^2) = t * Y 1 1 t / 2 / Z 1 1 t := by
  have hn := (Spos (h:=1) (s:=0) (by decide) le_rfl).ne'
  unfold L₂ Y Z
  rw [one_mul]
  field_simp

theorem oddXY (r t : ℝ) : L₁ (2*(r*t)^2) = t * Y 2 r t / Z 2 r t := by
  have hn := (Spos (h:=2) (s:=0) (by decide) le_rfl).ne'
  unfold L₁ Y Z
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  field_simp

theorem oddNormal (t : ℝ) : 2*(rr*t)^2 = t^2 := by
  unfold rr
  rw [mul_pow, div_pow, sq_sqrt (by norm_num)]
  ring

theorem posOne (ht : 0 < t) (ht2 : t^2 ≤ 3/4) : 0 < 1-cc*t := by
  have he := mul_le_mul ccInterval.2.le (tbound ht2) ht.le (by norm_num)
  linarith

theorem posFull (ht : 0 < t) (ht2 : t^2 ≤ 3/4) : 0 < 1-2*bb*t+aa*bb*t^2 :=
  (Zpos (h:=1) (by decide) 1 t).trans_le (ZfullBounds ht ht2).2

theorem posScaled (ht : 0 < t) (ht2 : t^2 ≤ 3/4) : 0 < 1-bb*(1-t/80)*t := by
  have hl := (ZoddBounds ht ht2 (r:=3/4) (by norm_num) le_rfl).2
  rw [jScaled] at hl
  exact (Zpos (h:=2) (by decide) (3/4) t).trans_le hl

theorem boundOdd (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    L₁ (t^2) ≤ cc*t/(1-cc*t) := by
  have hr := rrInterval
  have he := (YoddBounds ht ht2 hr.1 hr.2).2
  have hd := (ZoddBounds ht ht2 hr.1 hr.2).1
  nth_rw 1 [← oddNormal t]
  rw [oddXY]
  have hc := ccPos
  exact div_le_div₀ (by positivity) (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right he ht.le)
    (posOne ht ht2) hd

theorem boundScaled (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    bb*t*(1-t/80)/(1-bb*(1-t/80)*t) ≤ L₁ (9*t^2/8) := by
  rw [show 9*t^2/8 = 2*(3/4*t)^2 by ring, oddXY]
  have hu := (YoddBounds ht ht2 (r:=3/4) (by norm_num) le_rfl).1
  have hd := (ZoddBounds ht ht2 (r:=3/4) (by norm_num) le_rfl).2
  rw [jScaled] at hu hd
  have hb := bbPos
  have h1 : 0 < 1-t/80 := by linarith [tbound ht2]
  have h2 : bb*t*(1-t/80) ≤ t*Y 2 (3/4) t := by
    linarith [mul_le_mul_of_nonneg_left hu ht.le]
  exact div_le_div₀ (le_trans (by positivity) h2) h2 (Zpos (by decide) _ _) hd

theorem boundFullLow (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    bb*t*(1-aa*t)/(1-2*bb*t+aa*bb*t^2) ≤ L₂ (t^2) := by
  rw [evenXY]
  have he := (YfullBounds ht ht2).1
  have hd := (ZfullBounds ht ht2).2
  have hs : 0 < 1-aa*t := by
    have := mul_le_mul aaInterval.2.le (tbound ht2) ht.le (by norm_num)
    linarith
  have hb := bbPos
  have hl : bb*t*(1-aa*t) ≤ t*Y 1 1 t / 2 := by
    linarith [mul_le_mul_of_nonneg_left he ht.le]
  exact div_le_div₀ (le_trans (by positivity) hl) hl (Zpos (by decide) _ _) hd

theorem boundFullHigh (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    L₂ (t^2) ≤ bb*t*(1+t/1000-aa*t)/(1-2*bb*(1+t/1000)*t+aa*bb*t^2) := by
  rw [evenXY]
  have he := (YfullBounds ht ht2).2
  have hd := (ZfullBounds ht ht2).1
  have hs : 0 < 1+t/1000-aa*t := by
    have := mul_le_mul aaInterval.2.le (tbound ht2) ht.le (by norm_num)
    linarith
  have hb := bbPos
  exact div_le_div₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left he ht.le])
    (denomPos ht ht2) hd


theorem boundOddLow (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    cc*t*(1-t/80) ≤ L₁ (t^2) := by
  have hr := rrInterval
  have hu := (YoddBounds ht ht2 hr.1 hr.2).1
  have hd := (ZoddBounds ht ht2 hr.1 hr.2).2
  change cc*(1-t/80) ≤ _ at hu
  change _ ≤ 1 - cc*(1-t/80)*t at hd
  have hc := ccPos
  have hh : 0 < 1-t/80 := by linarith [tbound ht2]
  have hZ : Z 2 rr t ≤ 1 := hd.trans (sub_le_self _ (by positivity))
  rw [← oddNormal t, oddXY, le_div_iff₀ (Zpos (by decide) _ _)]
  apply le_trans (mul_le_of_le_one_right (by positivity) hZ)
  linarith [mul_le_mul_of_nonneg_left hu ht.le]

end TransportAudit.Theta
