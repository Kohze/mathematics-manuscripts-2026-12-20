import TransportAudit.FiveJet

noncomputable section
namespace TransportAudit.Five

/- Period inequalities in the two possible signatures. The hypotheses are
   the Vieta equations for the real and complex roots of the unit. -/

lemma cubic_lower {u v w : ℝ} {a b : ℤ} (hu : 1 < u) (hw : w ≠ 0)
    (tr : (a : ℝ) = u + 2*v) (pairwise : (b : ℝ) = v^2+w^2+2*u*v)
    (prod : u*(v^2+w^2) = 1) :
    u+1 ≤ u^3 ∧ (u^3 = u+1 → a=0 ∧ b = -1) := by
  have ht : v^2+w^2 < 1 := by nlinarith
  have hc : -1 < v := by nlinarith [sq_nonneg w]
  have ha0 : (-1 : ℝ) < a := by linarith
  have ha1 : (-1 : ℤ) < a := by exact_mod_cast ha0
  have ha : 0 ≤ (a : ℝ) := by exact_mod_cast (show 0 ≤ a by omega)
  have he : (b : ℝ) - a = (1-u)*((1-v)^2+w^2) := by
    rw [tr, pairwise]
    linear_combination prod
  have hb0 : (b : ℝ) < a := by
    have hh := mul_neg_of_neg_of_pos (sub_neg.mpr hu)
      (add_pos_of_nonneg_of_pos (sq_nonneg (1-v)) (sq_pos_of_ne_zero hw))
    linarith
  have hb1 : b < a := by exact_mod_cast hb0
  have hb : (b : ℝ) ≤ a - 1 := by exact_mod_cast (show b ≤ a - 1 by omega)
  have id : u^3 - (u+1) = ((a : ℝ)-1-b)*u + a*(u-1)*u := by
    rw [tr, pairwise]
    linear_combination prod
  have h0 := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ u by linarith)
  have h1 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu.le)) (show 0 ≤ u by linarith)
  refine ⟨by linarith, fun h => ?_⟩
  have h2 : (a : ℝ)*(u-1)*u = 0 := by linarith
  have hz : (a : ℝ) = 0 := by
    by_contra hn
    exact (mul_ne_zero (mul_ne_zero hn (by linarith)) (by linarith)) h2
  have hz' : (a : ℝ)-1-b=0 := by
    have : ((a : ℝ)-1-b)*u = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by linarith)
  exact ⟨by exact_mod_cast hz, by exact_mod_cast (show (b : ℝ) = -1 by linarith)⟩

lemma plastic_min {u r : ℝ} (hu : 1 < u) (hr : 1 < r)
    (h : u+1 ≤ u^3) (e : r^3 = r+1) : r ≤ u := by
  have hi : 0 < (u^2+u*r+r^2-1) := by nlinarith
  by_contra! hlt
  have hz := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hi
  linarith

lemma quadratic_lower {u : ℝ} {a : ℤ} (hu : 1 < u)
    (ha : u^2 - a*u = 1 ∨ u^2 - a*u = -1) : u+1 ≤ u^2 := by
  rcases ha with h | h
  · have h0 : 0 < (a : ℝ) := by
      by_contra! hn
      nlinarith
    have h1 : 0 < a := by exact_mod_cast h0
    have h2 : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    nlinarith
  · have h0 : 2 < (a : ℝ) := by
      by_contra! hn
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne')]
    have h1 : 2 < a := by exact_mod_cast h0
    have h2 : 3 ≤ (a : ℝ) := by exact_mod_cast (show 3 ≤ a by omega)
    nlinarith

lemma golden_min {u r : ℝ} (hu : 1 < u) (hr : 1 < r)
    (h : u+1 ≤ u^2) (e : r^2 = r+1) : r ≤ u := by
  by_contra! hlt
  nlinarith

end TransportAudit.Five
