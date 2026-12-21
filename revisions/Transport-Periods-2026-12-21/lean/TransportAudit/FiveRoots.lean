import TransportAudit.FiveAngle

noncomputable section
namespace TransportAudit.Five

open Matrix

def support (r : ℝ) : Vec ℝ := ![r^2, r, r^2 - 1]
def action (A : Type) [Ring A] : Mat A := !![1, 1, -1; 1, 0, 0; 1, 0, -1]

lemma primal {r : ℝ} (hr : r^3 = r + 1) : action ℝ *ᵥ support r = r • support r := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, action, support, Fin.sum_univ_succ]
    <;> linarith only [hr]

lemma dual {s : ℂ} (hs : s^3 = s + 1) :
    (action ℂ)ᵀ *ᵥ zrow s = s • zrow s := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, action, zrow, Fin.sum_univ_succ]
  · linear_combination -hs
  · ring
  · linear_combination hs

lemma plastic_lower {r : ℝ} (hr : r^3 = r + 1) (h1 : 1 < r) : 5/4 < r := by
  by_contra! h
  have he : r^3 ≤ (5/4 : ℝ)^3 := by gcongr
  linarith

lemma plastic_pair {r : ℝ} (hr : r^3 = r + 1) (h1 : 1 < r) :
    ∃ s : ℂ, s.im ≠ 0 ∧ s^3 = s + 1 ∧ s^2 + r*s + ((r : ℂ)^2-1) = 0 := by
  let d := Real.sqrt (3*r^2-4)
  have he : 0 < 3*r^2-4 := by nlinarith [plastic_lower hr h1]
  have hd : 0 < d := Real.sqrt_pos.mpr he
  have hd2 : (d : ℂ)^2 = 3*(r : ℂ)^2-4 := by
    simpa using congrArg Complex.ofReal (Real.sq_sqrt he.le)
  let s : ℂ := (- (r : ℂ) + d*Complex.I)/2
  have hi : s.im ≠ 0 := by
    simp [s, Complex.div_ofNat_im, hd.ne']
  have hs : s^2 + r*s + ((r : ℂ)^2-1) = 0 := by
    unfold s
    linear_combination ((d : ℂ)^2 / 4) * Complex.I_sq - hd2 / 4
  have hr' : (r : ℂ)^3 = r + 1 := by exact_mod_cast hr
  exact ⟨s,hi,by linear_combination (s - r) * hs + hr',hs⟩

end TransportAudit.Five
