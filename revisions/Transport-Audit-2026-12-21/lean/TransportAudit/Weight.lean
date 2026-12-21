import TransportAudit.Normal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Even moments with an extra Gaussian factor. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory ProbabilityTheory TransportAudit.Arrays

def weight (h y : ℝ) := Real.exp (-h*y^2/2)

theorem weightedIntegrable {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    Integrable (fun y => y^n * weight h y) γ := by
  apply (normalIntegrable n).mono
  · have hc : Continuous (fun y => y^n * weight h y) := by unfold weight; fun_prop
    exact hc.aestronglyMeasurable
  filter_upwards with y
  rw [norm_mul]
  have hw : ‖weight h y‖ ≤ 1 := by
    rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) (sq_nonneg _)) (by norm_num)
  exact mul_le_of_le_one_right (norm_nonneg _) hw

lemma scaled (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (∫ y, y^n * weight h y ∂γ) = gm n / (Real.sqrt (1+h))^(n+1) := by
  let c := Real.sqrt (1+h)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c^2 = 1+h := Real.sq_sqrt (by linarith)
  have e (y : ℝ) : gaussianPDFReal 0 1 y • (y^n * weight h y) =
      (c^n)⁻¹ * (gaussianPDFReal 0 1 (c*y) • ((c*y)^n)) := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, sub_zero, mul_one, weight,
      mul_pow]
    have H : Real.exp (-(c^2*y^2)/2) = Real.exp (-(y^2)/2) * Real.exp (-h*y^2/2) := by
      rw [← Real.exp_add, hc']
      congr 1
      ring
    rw [H]
    field_simp
  have m : (∫ x, gaussianPDFReal 0 1 x • (x ^ n)) = gm n := by
    rw [← integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
    exact normalMoment n
  unfold γ
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp_rw [e]
  rw [integral_const_mul,
    Measure.integral_comp_mul_left (fun x => gaussianPDFReal 0 1 x • x^n) c,
    m, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
  change _ = _ / c^(n+1)
  rw [pow_succ]
  field_simp

end TransportAudit.Ordered
