import TransportAudit.Flow
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Any nontrivial multiplicative period of the quadratic spectrum
    of a rank-two lattice has square root at least the golden ratio. -/
noncomputable section
namespace TransportAudit.Spectrum

def RankTwo (L : AddSubgroup Plane) := ∃ v ∈ L, ∃ w ∈ L,
    v.1*w.2 - v.2*w.1 ≠ 0 ∧
    ∀ z ∈ L, ∃ i j : ℤ, z.1 = i*v.1 + j*w.1 ∧ z.2 = i*v.2 + j*w.2

variable {L : AddSubgroup Plane} {r : ℝ}

lemma trace (h : RankTwo L) {a b : ℝ} (stab : ∀ z ∈ L, (a*z.1,b*z.2) ∈ L) :
    ∃ k : ℤ, a+b = k := by
  obtain ⟨v,hv,w,hw,det,gen⟩ := h
  obtain ⟨i,j,h₁,h₂⟩ := gen _ (stab _ hv)
  obtain ⟨k,l,h₃,h₄⟩ := gen _ (stab _ hw)
  refine ⟨i+l, mul_right_cancel₀ det ?_⟩
  push_cast
  dsimp only at h₁ h₂ h₃ h₄
  linarith only [congrArg (· * w.2) h₁, congrArg (· * w.1) h₂,
    congrArg (· * v.2) h₃, congrArg (· * v.1) h₄]

lemma goldenBound (hr : 1 < r)
    (tr : (∃ k : ℤ, r⁻¹ + r = k) ∨ ∃ k : ℤ, -r⁻¹ + r = k) :
    Real.goldenRatio ≤ r := by
  have hp : 0 < r := by linarith
  by_contra! h
  have h₁ : r^2 - r - 1 < 0 := by
    nlinarith [Real.goldenRatio_sq, mul_pos (sub_pos.mpr h)
      (by linarith [Real.one_lt_goldenRatio] : 0 < Real.goldenRatio+r-1)]
  have he := inv_mul_cancel₀ hp.ne'
  rcases tr with ⟨k,hk⟩|⟨k,hk⟩
  · have lo : (2:ℝ) < k := by
      rw [← hk, ← mul_lt_mul_iff_left₀ hp]
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
    have hi : (k:ℝ) < 3 := by
      rw [← hk, ← mul_lt_mul_iff_left₀ hp]
      nlinarith
    have l : (2:ℤ) < k := by exact_mod_cast lo
    have u : k < (3:ℤ) := by exact_mod_cast hi
    omega
  · have lo : (0:ℝ) < k := by
      rw [← hk, ← mul_lt_mul_iff_left₀ hp]
      nlinarith
    have hi : (k:ℝ) < 1 := by
      rw [← hk, ← mul_lt_mul_iff_left₀ hp]
      nlinarith
    have l : (0:ℤ) < k := by exact_mod_cast lo
    have u : k < (1:ℤ) := by exact_mod_cast hi
    omega

theorem periodBound (hL : Regular L) (rank : RankTwo L) (hr : 1 < r)
    (period : ∀ u : ℝ, 0 < u → profile L (r^2*u) = profile L u) :
    Real.goldenRatio ≤ r := by
  have hp : 0 < r := by linarith
  apply goldenBound hr
  rcases symmetry hL hr.le period with h | h
  · left
    apply trace rank
    intro z hz
    have t := zoom_mem hp hz
    rw [h] at t
    simpa [zoom,div_eq_mul_inv,mul_comm] using t
  · right
    apply trace rank
    intro z hz
    have t := (h _).mp (zoom_mem hp hz)
    simpa [flip,zoom,div_eq_mul_inv,mul_comm] using t

end TransportAudit.Spectrum
