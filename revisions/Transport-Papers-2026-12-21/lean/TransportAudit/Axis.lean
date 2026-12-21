import TransportAudit.Support

/-! The period obstruction when at least one coordinate axis is isolated. -/
noncomputable section
namespace TransportAudit.Support
open Module

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  (X : ι → d → ℝ) (p : ι → ℝ) (r : d → ι)

def isolated (i : d) := ∀ j, i ≠ j → ∀ a, X a i * X a j = 0

def periodAxis (i : d) := ∀ a, X a i = 0 ∨ X a i = 1 ∨ X a i = -1

def centered := ∀ i, ∑ a, p a * X a i = 0

def second (i : d) := ∑ a, p a * X a i ^ 2
def fourth (i : d) := ∑ a, p a * X a i ^ 4

def residual (i : d) (a : ι) :=
  let c := fourth X p i / second X p i
  X a i ^ 3 - c * X a i - (1-c) * X a i ^ 2

variable (basis : ∀ i j, X (r i) j = if i = j then 1 else 0)
    (pos : ∀ a, 0 < p a) (third : zeroThird X p) (mean : centered X p)

include basis pos in
omit [Fintype d] in
theorem posSecond (i : d) : 0 < second X p i := by
  apply Finset.sum_pos'
  · intro a _
    exact mul_nonneg (pos a).le (sq_nonneg _)
  · exact ⟨r i,Finset.mem_univ _,by simpa [basis] using pos (r i)⟩

omit [Fintype d] [DecidableEq d] in
lemma residualZero {i : d} {a : ι} (h : X a i = 0) : residual X p i a = 0 := by
  simp [residual, h]

include basis pos third in
omit [Fintype d] in
theorem residualMem (i : d) (hi : isolated X i) :
    residual X p i ∈ LinearMap.ker (constraints X p r) := by
  let c := fourth X p i / second X p i
  have hc : c * second X p i = fourth X p i :=
    div_mul_cancel₀ _ (posSecond X p r basis pos i).ne'
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · funext j
    change (∑ a, p a * X a j * residual X p i a) = 0
    by_cases h : i = j
    · subst j
      have e (a) : p a * X a i * residual X p i a =
          p a * X a i ^ 4 - c * (p a * X a i ^ 2) -
            (1-c) * (p a * X a i * (X a i * X a i)) := by
        dsimp [residual,c]
        ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, third i i i]
      change fourth X p i - c * second X p i - (1-c) * 0 = 0
      rw [hc]
      ring
    · apply Finset.sum_eq_zero
      intro a _
      rcases mul_eq_zero.mp (hi j h a) with h₁ | h₂
      · rw [residualZero X p h₁, mul_zero]
      · rw [h₂, mul_zero, zero_mul]
  · funext j
    change residual X p i (r j) = 0
    by_cases h : j = i
    · simp [residual,basis,h]
    · exact residualZero X p (by simp [basis,h])

include basis pos third mean in
omit [Fintype d] in
theorem axisFromResidual (i : d) (hz : ∀ a, residual X p i a = 0) :
    periodAxis X i := by
  let c := fourth X p i / second X p i
  have h : (∑ a, p a * residual X p i a) = 0 := by simp [hz]
  have e (a) : p a * residual X p i a =
      p a * X a i * (X a i * X a i) - c * (p a * X a i) - (1-c) * (p a * X a i^2) := by
    dsimp [residual,c]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, third i i i, mean i,
    mul_zero, sub_zero, zero_sub, neg_eq_zero] at h
  have hc := (mul_eq_zero.mp h).resolve_right (posSecond X p r basis pos i).ne'
  have hc' : c = 1 := (sub_eq_zero.mp hc).symm
  intro a
  have he : X a i * ((X a i - 1) * (X a i + 1)) = 0 := by
    have hh := hz a
    change X a i^3 - c * X a i - (1-c)*X a i^2 = 0 at hh
    rw [hc'] at hh
    linarith
  rcases mul_eq_zero.mp he with h₀ | h₁
  · exact Or.inl h₀
  rcases mul_eq_zero.mp h₁ with h₂ | h₃
  · exact Or.inr (Or.inl (sub_eq_zero.mp h₂))
  · exact Or.inr (Or.inr (by linarith))

end TransportAudit.Support
