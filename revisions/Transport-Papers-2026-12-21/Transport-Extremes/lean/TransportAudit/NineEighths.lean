import TransportAudit.ThetaFractions
import TransportAudit.ThetaLarge
import TransportAudit.ThetaSlope

/-! Strict order and the universal nine-eighths bound for any two positive roots. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {s : ℝ}

theorem smallComparison (hs : 0 < s) (hs' : s ≤ 3/4) :
    L₁ s < L₂ s ∧ L₂ s < L₁ (9*s/8) := by
  let t := √s
  have ht : 0 < t := sqrt_pos.mpr hs
  have hsq : t^2 = s := sq_sqrt hs.le
  have ht2 : t^2 ≤ 3/4 := hsq.le.trans hs'
  rw [← hsq]
  constructor
  · apply lt_of_le_of_lt (boundOdd ht ht2)
    apply lt_of_lt_of_le _ (boundFullLow ht ht2)
    rw [div_lt_div_iff₀ (posOne ht ht2) (posFull ht ht2)]
    linarith only [mul_pos ht (firstMargin ht ht2)]
  · apply lt_of_le_of_lt (boundFullHigh ht ht2)
    apply lt_of_lt_of_le _ (boundScaled ht ht2)
    rw [div_lt_div_iff₀ (denomPos ht ht2) (posScaled ht ht2)]
    linarith only [mul_pos (mul_pos bbPos ht) (secondMargin ht ht2)]

theorem quotientComparison (hs : 0 < s) :
    L₁ s < L₂ s ∧ L₂ s < L₁ (9*s/8) := by
  rcases le_total s (3/4) with h|h
  · exact smallComparison hs h
  · exact largeComparison h

theorem nineEighths {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (sameLevel : L₁ x = L₂ y) : 1 < x/y ∧ x/y < 9/8 := by
  obtain ⟨hl,hu⟩ := quotientComparison hy
  rw [← sameLevel] at hl hu
  constructor
  · rw [one_lt_div hy]
    exact (L₁strict.lt_iff_lt (mem_Ioi.mpr hy) (mem_Ioi.mpr hx)).mp hl
  · rw [div_lt_iff₀ hy, div_mul_eq_mul_div]
    exact (L₁strict.lt_iff_lt (mem_Ioi.mpr hx) (mem_Ioi.mpr (by positivity))).mp hu

end TransportAudit.Theta
