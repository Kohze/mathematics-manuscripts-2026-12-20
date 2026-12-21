import TransportAudit.Triple
import TransportAudit.Axis
import Mathlib.Tactic.Push

/-! The finite-dimensional support obstruction used in Section 13.
    No hypotheses on lattice visits or transport are used here. -/
noncomputable section
namespace TransportAudit.Support

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  (X : ι → d → ℝ) (p : ι → ℝ) (r : d → ι)
  (basis : ∀ i j, X (r i) j = if i = j then 1 else 0)
  (pos : ∀ a, 0 < p a) (third : zeroThird X p) (mean : centered X p)

include basis pos third mean in
theorem axesOnly (hd : 2 ≤ Fintype.card d)
    (small : Fintype.card ι ≤ 2 * Fintype.card d + 1)
    (all : ∀ i, isolated X i) : ∃ i, periodAxis X i := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card d)
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  by_cases h : ∀ a, residual X p i a = 0
  · exact ⟨i,axisFromResidual X p r basis pos third mean i h⟩
  push Not at h
  obtain ⟨z,hz⟩ := h
  have hzi : X z i ≠ 0 := fun he => hz (residualZero X p he)
  have hzj := (mul_eq_zero.mp (all i j hji.symm z)).resolve_left hzi
  have hi := residualMem X p r basis pos third i (all i)
  have hj := residualMem X p r basis pos third j (all j)
  refine ⟨j,axisFromResidual X p r basis pos third mean j ?_⟩
  intro a
  have e := minor X p r basis pos third small hi hj z a
  rw [residualZero X p hzj, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hz

private lemma anotherIndex (hd : 3 ≤ Fintype.card d) (i j : d) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra ht
  have hs : (Finset.univ : Finset d) ⊆ {i,j} := by
    intro k _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : k = i
    · exact Or.inl h
    · exact Or.inr (by by_contra hn; exact ht ⟨k,h,hn⟩)
  have h := (Finset.card_le_card hs).trans (Finset.card_insert_le i {j})
  simp only [Finset.card_univ,Finset.card_singleton] at h
  omega

include basis pos third mean in
theorem higher (hd : 3 ≤ Fintype.card d)
    (small : Fintype.card ι ≤ 2 * Fintype.card d + 1) : ∃ i, periodAxis X i := by
  by_cases h : ∀ i, isolated X i
  · exact axesOnly X p r basis pos third mean (by omega) small h
  unfold isolated at h
  push Not at h
  obtain ⟨i,j,hij,z,hm⟩ := h
  obtain ⟨k,hki,hkj⟩ := anotherIndex hd i j
  have hk : isolated X k := by
    intro l hkl a
    by_contra hkl'
    have h₁ := minor X p r basis pos third small
      (mixedMem X p r basis third hij) (mixedMem X p r basis third hkl) z a
    have h₂ : X a i * X a j ≠ 0 := by
      intro he
      rw [he, zero_mul] at h₁
      exact mul_ne_zero hm hkl' h₁
    exact noTriple X p r basis pos third small hij hki.symm hkj.symm a
      (left_ne_zero_of_mul h₂) (right_ne_zero_of_mul h₂) (left_ne_zero_of_mul hkl')
  have hz : X z k = 0 :=
    (mul_eq_zero.mp (hk i hki z)).resolve_right (left_ne_zero_of_mul hm)
  refine ⟨k,axisFromResidual X p r basis pos third mean k ?_⟩
  intro a
  have e := minor X p r basis pos third small (residualMem X p r basis pos third k hk)
    (mixedMem X p r basis third hij) a z
  rw [residualZero X p hz, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right hm

include basis pos third mean in
/-- At or below the indicated cardinalities the normalized support has a
    coordinate in {-1,0,1}. Thus it has a nonzero exact Fourier period. -/
theorem period (hd : 2 ≤ Fintype.card d)
    (small : Fintype.card ι ≤ if Fintype.card d = 2 then 4 else 2 * Fintype.card d + 1) :
    ∃ i, ∀ a, X a i = 0 ∨ X a i = 1 ∨ X a i = -1 := by
  split at small
  next h =>
    exact axesOnly X p r basis pos third mean hd (by omega)
      (noMixed X p r basis pos third (by omega))
  next h => exact higher X p r basis pos third mean (by omega) small

end TransportAudit.Support
