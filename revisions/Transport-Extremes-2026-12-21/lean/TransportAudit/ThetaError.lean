import TransportAudit.ThetaCore

/-! Exponential estimates with rational constants for the theta transformation. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {s : ℝ}

theorem firstT (hs : 0 < s) : exp (-s) ≤ T 1 s := by
  rw [← g_zero 1]
  exact (g_sum (by decide) hs).le_tsum 0 (fun _ _ => (gpos _ _ _).le)

theorem Ttail (hs : 0 < s) :
    T 1 s ≤ exp (-s) / (1 - exp (-(3*s))) := by
  have ha := (g_sum (h:=1) (by decide) hs).tsum_le_tsum
    (fun n => geom_bound hs.le 1 n 0) (geom_sum (h:=1) (by decide) hs 0).summable
  rw [(geom_sum (h:=1) (by decide) hs 0).tsum_eq, g_zero,
    show -s * ((↑(1:ℕ):ℝ)^2 + 2*↑(1:ℕ)*v 1 0) = -(3*s) by simp [v]; ring] at ha
  exact ha

theorem Tlarge (hs : 5 ≤ s) : 2 * T 1 s ≤ 3 * exp (-s) := by
  have ht := Ttail (s:=s) (by linarith)
  have he : exp (-(3*s)) ≤ 1 / 3 := by
    rw [exp_neg]
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
      (by linarith [add_one_le_exp (3*s)] : (3:ℝ) ≤ exp (3*s))
  have hl := div_le_div_of_nonneg_left (exp_pos (-s)).le
    (by norm_num : (0:ℝ)<1-1/3) (sub_le_sub_left he 1)
  norm_num at hl
  linarith

theorem oddErrorPos (hs : 5 ≤ s) : 0 ≤ 2*T 1 s - 4*T 1 (4*s) := by
  have ha : 3 * exp (-(4*s)) ≤ exp (-s) := by
    rw [show -(4*s) = -(3*s) + -s by ring, exp_add, ← mul_assoc, exp_neg (3*s)]
    apply mul_le_of_le_one_left (exp_pos _).le
    rw [← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [add_one_le_exp (3*s)]
  linarith [firstT (s := s) (by linarith), Tlarge (s := 4*s) (by linarith)]

theorem expThreeQuarters : (21:ℝ)/10 < exp (3/4) := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  linarith

theorem expShort : (300:ℝ) ≤ exp (29/5) := by
  have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 29/40) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hh
  rw [show (29:ℝ)/5 = (↑(8:ℕ):ℝ)*(29/40) by norm_num, exp_nat_mul]
  have hl : (41:ℝ)/20 ≤ exp (29/40) := by linarith
  exact le_trans (by norm_num : (300:ℝ) ≤ (41/20:ℝ)^8) (by gcongr)

theorem expLong : (4000:ℝ) ≤ exp 12 := by
  rw [show (12:ℝ) = (↑(16:ℕ):ℝ)*(3/4) by norm_num, exp_nat_mul]
  have hx := expThreeQuarters.le
  exact le_trans (by norm_num : (4000:ℝ) ≤ (21/10:ℝ)^16) (by gcongr)

theorem expScale {x a : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    exp a * x ≤ a * exp x := by
  have hl : x ≤ a * exp (x-a) := by
    nlinarith [add_one_le_exp (x-a), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)]
  calc
    _ ≤ exp a * (a * exp (x-a)) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_comm (exp a), mul_assoc, ← exp_add, add_sub_cancel]

theorem expErr {a b k e t x : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hk : k ≤ exp a)
    (ht : 0 < t) (ht' : t ≤ 87/100) (hax : a ≤ x) (hb' : b ≤ x*t^2)
    (he : 0 ≤ e) (_hk' : 0 ≤ k) (hc : 3*a*(87/100) ≤ e*k*b) :
    3 * exp (-x) ≤ e*t := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ (show 0 < a*t by linarith [mul_pos (by linarith : 0<a) ht])
  calc
    3*(a*t) ≤ 3*a*(87/100) := by rw [← mul_assoc]; gcongr
    _ ≤ e*k*b := hc
    _ ≤ e*exp a*(x*t^2) := by gcongr
    _ = e*t^2*(exp a*x) := by ring
    _ ≤ e*t^2*(a*exp x) := by exact mul_le_mul_of_nonneg_left (expScale ha hax) (by positivity)
    _ = e*t*exp x*(a*t) := by ring


theorem scaleT {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 87/100)
    (ht2 : t^2 ≤ 3/4) (hx : 4.36 ≤ x*t^2) :
    5 ≤ x ∧ 2 * T 1 x ≤ t/80 := by
  have ha : 29/5 ≤ x := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (pow_pos ht 2)]
  have he := expErr (a:=29/5) (b:=4.36) (e:=1/80)
    (by norm_num) (by norm_num) expShort ht ht' ha hx
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith [Tlarge (s:=x) (by linarith)]⟩

theorem scaleTall {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 87/100)
    (ht2 : t^2 ≤ 3/4) (hx : 9.8 ≤ x*t^2) :
    2 * T 1 x ≤ t/1000 := by
  have ha : 12 ≤ x := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (pow_pos ht 2)]
  have he := expErr (a:=12) (b:=9.8) (e:=1/1000)
    (by norm_num) (by norm_num) expLong ht ht' ha hx
    (by norm_num) (by norm_num) (by norm_num)
  linarith [Tlarge (s:=x) (by linarith)]

end TransportAudit.Theta
