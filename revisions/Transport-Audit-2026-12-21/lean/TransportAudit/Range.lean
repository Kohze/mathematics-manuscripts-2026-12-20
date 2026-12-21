import TransportAudit.Attainment

/-! No gaps occur in the range of the reference-change error. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped NNReal InnerProductSpace

variable {K : ℝ≥0} {R b e : ℝ}

lemma middle (hR : 0 ≤ R) (hb : 0 ≤ b)
    (lo : -((K:ℝ)*R^2) ≤ e) (hi : e ≤ (K:ℝ)*R^2) :
    Attains K R b e := by
  by_cases z : R = 0
  · subst R
    have H := simple_endpoint (K := K) (le_refl (0:ℝ)) hb 0 (by simp)
    rw [show e = 0 * (0:ℝ)^2 by nlinarith]
    exact H
  have hp := sq_pos_of_ne_zero z
  have h : |e/R^2| ≤ (K:ℝ) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact abs_le.mpr ⟨lo,hi⟩
  have H := simple_endpoint hR hb _ h
  rwa [div_mul_cancel₀ _ hp.ne'] at H

lemma extension (hR : 0 ≤ R) (hb : 0 ≤ b) (hK : 1 < (K:ℝ))
    (lo : -((K:ℝ)*R^2)-loss K R b ≤ e) (hi : e < -((K:ℝ)*R^2)) :
    Attains K R b e := by
  let t := Real.sqrt (e+(K:ℝ)*R^2+(R+b)^2)
  let a := max 0 (R+2*b/(K:ℝ)-b)
  have hlo : a^2 ≤ e+(K:ℝ)*R^2+(R+b)^2 := by
    unfold loss at lo
    rw [ite_eq_right (not_le.mpr hK)] at lo
    unfold a
    linarith
  have ha : 0 ≤ a := le_max_left _ _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t^2 = e+(K:ℝ)*R^2+(R+b)^2 := Real.sq_sqrt ((sq_nonneg _).trans hlo)
  have hs : a ≤ t := (Real.le_sqrt ha ((sq_nonneg _).trans hlo)).mpr hlo
  have ht' : t < R+b := by nlinarith
  let x := (t-R+b)/2
  have hk : 0 < (K:ℝ) := by linarith
  have hx : b/(K:ℝ) ≤ x := by
    have hc : R+2*b/(K:ℝ)-b ≤ t := le_trans (le_max_right _ _) hs
    rw [show 2*b/(K:ℝ) = 2*(b/K) by ring] at hc
    unfold x
    linarith
  have hb' : 0 < b := by
    by_contra! h
    have h₀ : b = 0 := by linarith
    have h₁ : R+2*b/(K:ℝ)-b ≤ t := le_trans (le_max_right _ _) hs
    rw [h₀] at h₁ ht'
    simp only [mul_zero,zero_div,add_zero,sub_zero] at h₁ ht'
    linarith
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hm : b/x ≤ (K:ℝ) := (div_le_iff₀ hx').mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp hx)
  have h := flipped_endpoint hR hb hx'.le (by unfold x; linarith)
    (by positivity) hm (div_mul_cancel₀ _ hx'.ne')
  rw [show 2*x+R-b = t by unfold x; ring, ht₂] at h
  convert! h using 1
  ring

/-- This is the entire set of errors on the real line. The inequality for
    every allowed Hilbert space is sharpReference. -/
theorem exactRange (K : ℝ≥0) (hR : 0 ≤ R) (hb : 0 ≤ b) (e : ℝ) :
    Attains K R b e ↔ -((K:ℝ)*R^2)-loss K R b ≤ e ∧ e ≤ (K:ℝ)*R^2 := by
  constructor
  · rintro ⟨σ,ν,φ,u,hσ,hν,hx,hy,grad,lip,he,hb',rfl⟩
    have H := sharpReference hx hy grad lip
    dsimp only at H
    rwa [he,hb'] at H
  · rintro ⟨lo,hi⟩
    rcases le_or_gt (-((K:ℝ)*R^2)) e with he|he
    · exact middle hR hb he hi
    have hk : 1 < (K:ℝ) := by
      by_contra! h
      rw [loss,ite_eq_left h] at lo
      linarith
    exact extension hR hb hk lo he

end TransportAudit.Reference
