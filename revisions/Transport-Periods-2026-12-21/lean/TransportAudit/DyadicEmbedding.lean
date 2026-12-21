import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Transport of algebraic equalities to a dyadic normed field.
The embedding below is an abstract ring homomorphism, with no topological assertion. -/

noncomputable section
namespace TransportAudit.Dyadic
open Cardinal
open scoped Cardinal

theorem complexEmbedding : Nonempty (ℂ →+* ℂ_[2]) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℤ ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℤ ℂ_[2]
  have hC : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  have hd := continuum_le_cardinal_of_nontriviallyNormedField ℂ_[2]
  have hD : ℵ₀ < #ℂ_[2] := aleph0_lt_continuum.trans_le hd
  have hc : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
          hs (le_of_eq mk_int) hC,
        ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
          ht (le_of_eq mk_int) hD, mk_complex]
    exact hd
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hc
  let v : s → ℂ_[2] := (Subtype.val : t → ℂ_[2]) ∘ e
  have hv : AlgebraicIndependent ℤ v := ht.1.comp e e.injective
  let R := Algebra.adjoin ℤ (Set.range (Subtype.val : s → ℂ))
  let S := Algebra.adjoin ℤ (Set.range v)
  let f : R ≃+* S := hs.1.aevalEquiv.symm.toRingEquiv.trans hv.aevalEquiv.toRingEquiv
  let i : R →+* ℂ_[2] := S.subtype.comp f.toRingHom
  let : Algebra R ℂ_[2] := i.toAlgebra
  have : Module.IsTorsionFree R ℂ_[2] :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (Subtype.val_injective.comp f.injective)
  have : Algebra.IsAlgebraic R ℂ := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : ℂ →ₐ[R] ℂ_[2]).toRingHom⟩

lemma padicTwoSmall : ‖(2:ℂ_[2])‖ < 1 := by
  have h := PadicComplex.norm_extends' 2 (2:ℚ_[2])
  have hp := Padic.norm_p (p := 2)
  norm_num at hp
  rw [← h] at hp
  rw [show (2:ℚ_[2]) = ((2:ℕ) : ℚ_[2]) by norm_num, map_natCast, PadicComplex.coe_natCast,
    Nat.cast_ofNat] at hp
  linarith

lemma padicRoots (x : ℂ_[2]) : ∃ c : ℂ_[2], c^2 = x :=
  IsAlgClosed.exists_pow_nat_eq x (by decide)

end TransportAudit.Dyadic
