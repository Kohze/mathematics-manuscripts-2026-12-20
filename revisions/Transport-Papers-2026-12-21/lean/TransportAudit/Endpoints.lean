import TransportAudit.StrictOrder

/-! A certified interval strictly between the two optimal fourth powers. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory TransportAudit.Arrays

def bell (h y : ℝ) := Real.sqrt (1+h) * weight h y

lemma weight_pow (h y : ℝ) (n : ℕ) : weight h y ^ n = weight (n*h) y := by
  unfold weight
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma bell_pow4 {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    bell h y ^ 4 = (1+h)^2 * weight (4*h) y := by
  rw [bell,mul_pow,weight_pow,show (4:ℕ) = 2*2 from rfl, pow_mul,
    Real.sq_sqrt (by linarith)]
  norm_num

lemma weight_mean {h : ℝ} (hh : 0 ≤ h) :
    (∫ y, weight h y ∂γ) = 1 / Real.sqrt (1+h) := by
  simpa [gm] using scaled h hh 0

lemma weight_int {h : ℝ} (hh : 0 ≤ h) : Integrable (weight h) γ := by
  simpa using weightedIntegrable hh 0

theorem bellWitness {h : ℝ} (hh : 0 ≤ h) : Witness (bell h) := by
  constructor
  · exact (weight_int hh).const_mul _
  · simp_rw [bell_pow4 hh]
    exact (weight_int (by positivity)).const_mul _
  · unfold bell
    rw [integral_const_mul, weight_mean hh]
    field_simp

lemma bellF {h : ℝ} (hh : 0 ≤ h) :
    F (trial (bell h)) = 3*(1+h)^2 / Real.sqrt (1+4*h) := by
  rw [fourth_trial]
  simp_rw [bell_pow4 hh]
  rw [integral_const_mul, weight_mean (by positivity)]
  ring

lemma bellM {h : ℝ} (hh : 0 ≤ h) :
    M (trial (bell h)) = (1+h) / (Real.sqrt (1+2*h))^3 := by
  rw [mixed_trial]
  have e (y : ℝ) : y^2 * bell h y^2 = (1+h) * (y^2 * weight (2*h) y) := by
    rw [bell, mul_pow, Real.sq_sqrt (by linarith), weight_pow]
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, scaled (2*h) (by positivity)]
  norm_num [gm]
  ring

theorem endpoints : L₄ (1/6) 1 < 3275/1000 ∧ 3342/1000 < L₄ 1 (1/6) := by
  constructor
  · have hh : (0 : ℝ) ≤ 4/5 := by norm_num
    have hu := admissible (bellWitness hh)
    apply lt_of_le_of_lt (trialUpper hu _ _)
    rw [price_formula hu, bellF hh, bellM hh]
    have h₁ : 20493/10000 ≤ Real.sqrt (1+4*(4/5)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h₂ : 16124/10000 ≤ Real.sqrt (1+2*(4/5)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    apply lt_of_le_of_lt (b := (1/6:ℝ)^2 * (3*(1+4/5)^2 / (20493/10000)) +
        2*(1/6)*1*((1+4/5) / (16124/10000)^3) + 3*1^2)
    · gcongr
    norm_num
  · exact lt_of_lt_of_le (by norm_num) (lower 1 (1/6) (by norm_num) (by norm_num))

end TransportAudit.Ordered
