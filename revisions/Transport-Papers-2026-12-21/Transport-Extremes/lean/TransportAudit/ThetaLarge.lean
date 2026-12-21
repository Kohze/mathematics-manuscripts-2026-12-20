import TransportAudit.ThetaError

/-! Uniform tail estimates above the split point. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {h : ℕ} {s : ℝ}

theorem firstS (hh : 1 ≤ h) (hs : 0 < s) : exp (-s) ≤ S h s := by
  rw [← f_zero h]
  exact (f_sum hh hs.le).le_tsum 0 (fun _ _ => (fpos _ _ _).le)

theorem Ttail1 (hh : 1 ≤ h) (hs : 0 < s) :
    T h s ≤ exp (-s) + g h s 1 / (1 - exp (-s * ((h:ℝ)^2 + 2*h*v h 1))) := by
  unfold T
  rw [(g_sum hh hs).tsum_eq_zero_add, g_zero]
  have hl := ((summable_nat_add_iff 1).2 (g_sum hh hs)).tsum_le_tsum
    (fun n => geom_bound hs.le h n 1) (geom_sum hh hs 1).summable
  rw [(geom_sum hh hs 1).tsum_eq] at hl
  exact add_le_add_right hl _

theorem expLargeBound (hs : 3/4 ≤ s) : exp (-s) ≤ 12/25 := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  linarith [expThreeQuarters, exp_le_exp.mpr hs]

theorem tailExponent (hs : 3/4 ≤ s) :
    exp (-(5*s)) ≤ 1/32 ∧ exp (-(8*s)) ≤ 1/32 := by
  have he : exp (-(5*s)) ≤ 1/32 := by
    rw [show -(5*s) = (↑(5:ℕ):ℝ)*(-s) by push_cast; ring, exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (exp_pos _).le (expLargeBound hs) 5) (by norm_num)
  exact ⟨he, (exp_le_exp.mpr (by linarith : -(8*s) ≤ -(5*s))).trans he⟩

theorem T1Bound (hs : 3/4 ≤ s) :
    T 1 s < (9/8)*exp (-s) := by
  have h := Ttail1 (h:=1) (by decide) (s:=s) (by linarith)
  rw [show -s * ((↑(1:ℕ):ℝ)^2 + 2*↑(1:ℕ)*v 1 1) = -(5*s) by norm_num [v]; ring,
    show g 1 s 1 = exp (-s) * exp (-s)^3 by
      unfold g; rw [← exp_nat_mul, ← exp_add]; norm_num [v]; ring] at h
  have hu : exp (-s) ^ 3 ≤ (12/25:ℝ)^3 :=
    pow_le_pow_left₀ (exp_pos _).le (expLargeBound hs) 3
  apply lt_of_le_of_lt h
  rw [mul_div_assoc]
  have ha := (tailExponent hs).1
  have hb : exp (-s)^3 / (1 - exp (-(5*s))) < 1/8 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith [mul_lt_mul_of_pos_left hb (exp_pos (-s))]

theorem T2Bound (hs : 3/4 ≤ s) :
    T 2 (s/2) < exp (-(s/2)) * (1+(3/5)*exp (-(3*s))) := by
  have h := Ttail1 (h:=2) (by decide) (s:=s/2) (by linarith)
  rw [show -(s/2)*((↑(2:ℕ):ℝ)^2+2*↑(2:ℕ)*v 2 1) = -(8*s) by norm_num [v]; ring,
    show g 2 (s/2) 1 = exp (-(s/2))*exp (-(3*s))*exp (-s) by
      unfold g; rw [← exp_add, ← exp_add]; norm_num [v]; ring] at h
  have ha := (tailExponent hs).2
  have hb : exp (-s)/(1-exp (-(8*s))) < 3/5 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith [expLargeBound hs]
  apply lt_of_le_of_lt h
  rw [mul_div_assoc]
  linarith [mul_lt_mul_of_pos_left hb (mul_pos (exp_pos (-(s/2))) (exp_pos (-(3*s))))]

theorem lowerExtra (hs : 0 < s) : 3/4*exp (-s)*exp (-(3*s)) ≤ T 1 s - S 1 s := by
  have h := ((g_sum (h:=1) (by decide) hs).sub (f_sum (by decide) hs.le)).le_tsum 1
    (fun n _ => sub_nonneg.mpr (f_le_g _ _ n))
  rw [Summable.tsum_sub (g_sum (by decide) hs) (f_sum (by decide) hs.le)] at h
  rw [show f 1 s 1 = g 1 s 1 / 4 by norm_num [f,v],
    show g 1 s 1 = exp (-s)*exp (-(3*s)) by unfold g; rw [← exp_add]; norm_num [v]; ring] at h
  unfold S T
  linarith


theorem L₁ge (hs : 0 < s) : s ≤ L₁ s := by
  unfold L₁
  rw [le_div_iff₀ (Spos (by decide) (half_pos hs).le)]
  exact mul_le_mul_of_nonneg_left (SleT (by decide) (half_pos hs)) hs.le

theorem L₂ge (hs : 0 < s) : s ≤ L₂ s := by
  unfold L₂
  rw [le_div_iff₀ (Spos (by decide) hs.le)]
  exact mul_le_mul_of_nonneg_left (SleT (by decide) hs) hs.le

theorem largeComparison (hs : 3/4 ≤ s) :
    L₁ s < L₂ s ∧ L₂ s < L₁ (9*s/8) := by
  have ha : 0 < s := by linarith
  have hb := firstS (h:=1) (by decide) ha
  have he := firstS (h:=2) (by decide) (half_pos ha)
  have hc : S 1 s < (9/8)*exp (-s) := (SleT (by decide) ha).trans_lt (T1Bound hs)
  have hl : T 1 s ≥ (1+(3/5)*exp (-(3*s)))*S 1 s := by
    have hh := mul_lt_mul_of_pos_right hc (exp_pos (-(3*s)))
    linarith [lowerExtra ha, mul_pos (exp_pos (-s)) (exp_pos (-(3*s)))]
  constructor
  · apply lt_of_lt_of_le (b:=s*(1+3/5*exp (-(3*s))))
    · unfold L₁
      rw [div_lt_iff₀ (Spos (by decide) (half_pos ha).le), mul_assoc]
      apply mul_lt_mul_of_pos_left _ ha
      apply lt_of_lt_of_le (T2Bound hs)
      rw [mul_comm (exp (-(s/2)))]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    · unfold L₂
      rw [le_div_iff₀ (Spos (by decide) ha.le), mul_assoc]
      exact mul_le_mul_of_nonneg_left hl ha.le
  · apply lt_of_lt_of_le _ (L₁ge (s:=9*s/8) (by positivity))
    unfold L₂
    rw [div_lt_iff₀ (Spos (by decide) ha.le)]
    linarith [mul_lt_mul_of_pos_left (T1Bound hs) ha, mul_le_mul_of_nonneg_left hb ha.le]

end TransportAudit.Theta
