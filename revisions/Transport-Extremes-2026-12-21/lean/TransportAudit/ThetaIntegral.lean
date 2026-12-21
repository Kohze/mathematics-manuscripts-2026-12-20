import TransportAudit.ThetaEnvelope

/-! Recover sharp denominator inequalities by integration from zero. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {h : ℕ} {r t : ℝ}

theorem zBarrier (hh : 1 ≤ h) (hr : 0 < r) (ht : 0 < t)
    {w z : ℝ} (hY : ∀ x ∈ Ioo 0 t, w - 2*z*x ≤ Y h r x) :
    Z h r t ≤ 1 - w*t + z*t^2 := by
  let f := fun x => Z h r x - (1 - w*x + z*x^2)
  have hc : ContinuousOn f (Icc 0 t) := by
    have := Zcontinuity hh r
    unfold f
    fun_prop
  have hd : ∀ x ∈ interior (Icc 0 t), HasDerivAt f (-Y h r x + w - 2*z*x) x := by
    rw [interior_Icc]
    intro x hx
    dsimp [f]
    convert! (Zderiv hh hr hx.1).sub
      (((hasDerivAt_id' x).const_mul w).const_sub 1 |>.add
        (((hasDerivAt_id' x).pow 2).const_mul z)) using 1
    simp
    ring
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd x hx).deriv]
      rw [interior_Icc] at hx
      linarith [hY x hx])
  have he := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  simp [f, Zstart hh] at he
  linarith

theorem zBarrierBelow (hh : 1 ≤ h) (hr : 0 < r) (ht : 0 < t)
    {w z : ℝ} (hY : ∀ x ∈ Ioo 0 t, Y h r x ≤ w - 2*z*x) :
    1 - w*t + z*t^2 ≤ Z h r t := by
  let f := fun x => Z h r x - (1 - w*x + z*x^2)
  have hc : ContinuousOn f (Icc 0 t) := by
    have := Zcontinuity hh r
    unfold f
    fun_prop
  have hd : ∀ x ∈ interior (Icc 0 t), HasDerivAt f (-Y h r x + w - 2*z*x) x := by
    rw [interior_Icc]
    intro x hx
    dsimp [f]
    convert! (Zderiv hh hr hx.1).sub
      (((hasDerivAt_id' x).const_mul w).const_sub 1 |>.add
        (((hasDerivAt_id' x).pow 2).const_mul z)) using 1
    simp
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hd x hx).deriv]
      rw [interior_Icc] at hx
      linarith [hY x hx])
  have he := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  simp [f, Zstart hh] at he
  linarith

theorem ZfullBounds (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    1 - 2*bb*(1+t/1000)*t + aa*bb*t^2 ≤ Z 1 1 t ∧
    Z 1 1 t ≤ 1 - 2*bb*t + aa*bb*t^2 := by
  have hb : 0 < bb := by unfold bb; positivity
  constructor
  · apply zBarrierBelow (by decide) (by norm_num) ht
    intro x hx
    have he := YfullBounds hx.1 (le_trans (pow_le_pow_left₀ hx.1.le hx.2.le 2) ht2)
    linarith [mul_lt_mul_of_pos_left hx.2 hb]
  · apply zBarrier (by decide) (by norm_num) ht
    intro x hx
    have he := YfullBounds hx.1 (le_trans (pow_le_pow_left₀ hx.1.le hx.2.le 2) ht2)
    linarith

theorem ZoddBounds (ht : 0 < t) (ht2 : t^2 ≤ 3/4) (hr : 0 < r) (hr' : r ≤ 3/4) :
    1-jj r*t ≤ Z 2 r t ∧ Z 2 r t ≤ 1-jj r*(1-t/80)*t := by
  have hb : 0 < jj r := by unfold jj; positivity
  constructor
  · suffices 1-jj r*t + 0*t^2 ≤ Z 2 r t by simpa
    apply zBarrierBelow (by decide) hr ht
    intro x hx
    have he := YoddBounds hx.1 (le_trans (pow_le_pow_left₀ hx.1.le hx.2.le 2) ht2) hr hr'
    linarith
  · suffices Z 2 r t ≤ 1-jj r*(1-t/80)*t + 0*t^2 by simpa
    apply zBarrier (by decide) hr ht
    intro x hx
    have he := YoddBounds hx.1 (le_trans (pow_le_pow_left₀ hx.1.le hx.2.le 2) ht2) hr hr'
    linarith [mul_lt_mul_of_pos_left hx.2 hb]

end TransportAudit.Theta
