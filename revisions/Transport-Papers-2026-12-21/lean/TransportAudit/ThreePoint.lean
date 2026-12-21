import TransportAudit.Golden

/-! The three-point example has positive weights, variance and zero skewness. -/
noncomputable section
namespace TransportAudit.Spectrum
open scoped goldenRatio

def p₂ := 2*φ/27
def p₁ := 2/3-φ*p₂
def p₀ := 1-p₁-p₂

def centeredMoment (k : ℕ) := p₀*(-2/3)^k + p₁*(1-2/3)^k + p₂*(φ-2/3)^k

theorem threePoint :
    0 < p₀ ∧ 0 < p₁ ∧ 0 < p₂ ∧ p₀+p₁+p₂ = 1 ∧ centeredMoment 1 = 0 ∧
    centeredMoment 2 = (6+2*φ)/27 ∧ 0 < centeredMoment 2 ∧ centeredMoment 3 = 0 ∧
    centeredMoment 4 = (2+8*φ)/81 := by
  have e := Real.goldenRatio_sq
  have u := Real.goldenRatio_lt_two
  have l := Real.one_lt_goldenRatio
  have h₃ := congrArg (· * φ) e
  have h₄ := congrArg (· * φ^2) e
  have h₅ := congrArg (· * φ^3) e
  unfold centeredMoment p₀ p₁ p₂
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end TransportAudit.Spectrum
