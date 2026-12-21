import TransportAudit.FiveLaw

noncomputable section
namespace TransportAudit.Five

open Matrix

def complexMatrix (A : Mat ℝ) : Mat ℂ := A.map Complex.ofReal

lemma complex_cov (x : Point) :
    complexMatrix (covariance (prob x) lift) = cov (complexify x) := by
  rw [lifted_cov]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix, cov, complexify]

/-- An actual probability law with five distinct atoms, zero third and
fourth cumulants and the inverse-covariance isotropy of the dual vector.
The two dilation identities use the same integer matrix. -/
theorem plasticFive : ∃ x ∈ cube center radius, ∃ s : ℂ,
    1 < x 4 ∧ x 4 ^ 3 = x 4 + 1 ∧ s.im ≠ 0 ∧ s^3 = s + 1 ∧
    (∀ i, 0 < prob x i) ∧ (∑ i, prob x i) = 1 ∧
    Function.Injective (nodes (x 4)) ∧ (∀ i, nodes (x 4) i = support (x 4) ⬝ᵥ lift i) ∧
    0 < moment (prob x) (nodes (x 4)) 2 ∧ moment (prob x) (nodes (x 4)) 3 = 0 ∧
    moment (prob x) (nodes (x 4)) 4 = 3 * (moment (prob x) (nodes (x 4)) 2)^2 ∧
    action ℝ *ᵥ support (x 4) = x 4 • support (x 4) ∧
    (action ℂ)ᵀ *ᵥ zrow s = s • zrow s ∧
    0 < (covariance (prob x) lift).det ∧
    qform (complexMatrix (covariance (prob x) lift))⁻¹ (zrow s) (zrow s) = 0 := by
  obtain ⟨x,⟨hx,hz⟩,_⟩ := unique_root
  obtain ⟨h3,h4,hr⟩ := moment_equations hz
  obtain ⟨_,_,_,_,_,h1⟩ := feasible hx
  obtain ⟨s,hsi,hs,hq⟩ := plastic_pair hr h1
  have ha := distinct hr h1
  have hp := prob_positive hx
  refine ⟨x,hx,s,h1,hr,hsi,hs,hp,prob_sum x,ha,observed _,variance_pos hp ha,h3,h4,
    primal hr,dual hs,?_,?_⟩
  · rw [lifted_cov]
    exact det_positive hx
  · rw [complex_cov]
    exact angle hz hq

end TransportAudit.Five
