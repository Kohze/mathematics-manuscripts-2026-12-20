import TransportAudit.Trial
import TransportAudit.Lower

/-! Quantitative strict order at every unequal positive pair of variances. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory TransportAudit.Arrays

lemma nonempty (a b : ℝ) : (price a b '' {u | Feasible u}).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ (admissible polyWitness)⟩

theorem lower (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    3*a^2 + 2*a*b + b^2/3 ≤ L₄ a b := by
  apply le_csInf (nonempty a b)
  rintro _ ⟨u,hu,rfl⟩
  have h : Feasible u := hu
  rw [price_formula h]
  have h₁ := tradeoff h (r := a^2) (s := a*b) (by positivity) (by positivity)
  have e : 8*(a*b)^2/(3*a^2) = 8*b^2/3 := by field_simp
  rw [e] at h₁
  linarith

theorem upper (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    L₄ a b ≤ 3*a^2 + 2*a*b + 3*b^2 - 159/500*(a*b) := by
  have h := admissible polyWitness
  apply le_trans (trialUpper h a b)
  rw [price_formula h, polyF, polyM]
  linarith [mul_le_mul_of_nonneg_left hab ha.le]

theorem gap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    L₄ a b + min ((b^2-a^2)/128) (a*b/40) ≤ L₄ b a := by
  have hb : 0 < b := ha.trans_le hab
  apply le_csInf (nonempty b a)
  rintro _ ⟨u,hu,rfl⟩
  have h : Feasible u := hu
  rw [price_formula h]
  rcases le_total (1/128) (F u - 3) with h₁|h₁
  · apply le_trans (add_le_add_right (min_le_left _ _) _)
    have h₂ := trialUpper h a b
    rw [price_formula h] at h₂
    have hs : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hab 2)
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hs]
  · apply le_trans (add_le_add_right (min_le_right _ _) _)
    have h₂ := tradeoff h (r := 18) (s := 1) (by norm_num) (by norm_num)
    have hm : 171/100 ≤ 2*M u := by linarith
    have hab' : 0 < a*b := mul_pos ha hb
    linarith only [upper a b ha hab, mul_le_mul_of_nonneg_left hm hab'.le,
      mul_le_mul_of_nonneg_left (excess h) (sq_nonneg b), hab']

theorem strictOrder {a b : ℝ} (ha : 0 < a) (hab : a < b) : L₄ a b < L₄ b a := by
  have hb := ha.trans hab
  have hs : 0 < b^2-a^2 := by nlinarith
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (lt_min (by positivity) (by positivity)))
    (gap ha hab.le)

end TransportAudit.Ordered
