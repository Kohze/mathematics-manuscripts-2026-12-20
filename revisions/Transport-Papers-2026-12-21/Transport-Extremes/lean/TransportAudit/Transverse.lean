import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.PSeries

/-! Planar observations at quadratic cost. Integrate the complete Gaussian
series, including both signs of every multiple, over the transverse space. -/
noncomputable section
namespace TransportAudit.Transverse
open MeasureTheory Real GaussianFourier

abbrev Y (k : ℕ) := EuclideanSpace ℝ (Fin k)
def zeta (m : ℕ) : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1)^m
def term (k j : ℕ) (y : Y k) : ℝ :=
  (2 / ((j : ℝ)+1)^2) * exp (-((j : ℝ)+1)^2 * ‖y‖^2)
def energy (k : ℕ) (y : Y k) : ℝ := ∑' j : ℕ, term k j y

theorem zetaSum {m : ℕ} (hm : 1 < m) :
    Summable fun j : ℕ => 1 / ((j : ℝ)+1)^m := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun j : ℕ => 1 / (j : ℝ)^m) 1).2
      (summable_one_div_nat_pow.mpr hm)

theorem zetaPos {m : ℕ} (hm : 1 < m) : 0 < zeta m := by
  exact (zetaSum hm).tsum_pos (fun i => by positivity) 0 (by norm_num)

theorem termNN (k j : ℕ) (y : Y k) : 0 ≤ term k j y := by
  unfold term
  positivity

theorem termSum (k : ℕ) (y : Y k) : Summable (fun j => term k j y) := by
  apply Summable.of_nonneg_of_le (fun j => termNN k j y) _ ((zetaSum (m := 2) (by decide)).mul_left 2)
  intro j
  simp only [term, ← mul_div_assoc, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)))

theorem gaussianPower {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (π / r^2) ^ ((k : ℝ)/2) = π ^ ((k : ℝ)/2) / r^k := by
  rw [div_rpow pi_pos.le (sq_nonneg _)]
  rw [← rpow_natCast_mul hr.le 2, show (↑(2 : ℕ) : ℝ) * (↑k / 2) = ↑k by push_cast; ring,
    rpow_natCast]

theorem termIntegral (k j : ℕ) :
    (∫ y : Y k, term k j y) =
      (2 * π ^ ((k : ℝ)/2)) * (1 / ((j : ℝ)+1)^(k+2)) := by
  simp only [term, integral_const_mul, integral_rexp_neg_mul_sq_norm (b := ((j : ℝ)+1)^2)
    (by positivity), Y, finrank_euclideanSpace_fin]
  rw [gaussianPower (by positivity), pow_add]
  field_simp

theorem termIntegrable (k j : ℕ) : Integrable (term k j) := by
  by_contra h
  have hpos : 0 < ∫ y : Y k, term k j y := by
    rw [termIntegral]
    positivity
  exact hpos.ne' (integral_undef h)

theorem energyIntegral (k : ℕ) :
    (∫ y : Y k, energy k y) = (2 * π ^ ((k : ℝ)/2)) * zeta (k+2) := by
  have sm := (zetaSum (m := k+2) (by omega)).mul_left (2 * π ^ ((k : ℝ)/2))
  have hs : Summable (fun j => ∫ y : Y k, ‖term k j y‖) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (termNN k _ _), termIntegral]
    exact sm
  unfold energy zeta
  rw [← integral_tsum_of_summable_integral_norm (termIntegrable k) hs]
  simp_rw [termIntegral, tsum_mul_left]

theorem planarConstant (k : ℕ) :
    π / (2 * zeta (k+2)) * (∫ y : Y k, energy k y) = π ^ ((k+2 : ℝ)/2) := by
  rw [energyIntegral, show ((k : ℝ)+2)/2 = 1 + (k : ℝ)/2 by ring, rpow_add pi_pos, rpow_one]
  have h := (zetaPos (m := k+2) (by omega)).ne'
  field_simp

end TransportAudit.Transverse
