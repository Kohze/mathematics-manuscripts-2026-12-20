import TransportAudit.Reference
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FunProp

/-! Taking the two infima in the sharp bound, without assuming optimal plans. -/
noncomputable section
namespace TransportAudit.Reference

variable {ι : Type*} [Nonempty ι]

theorem passInf {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ i, p (f i) ≤ q (f i)) : p (sInf (Set.range f)) ≤ q (sInf (Set.range f)) := by
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨i,rfl⟩; exact hf i⟩
  have hsub : Set.range f ⊆ {x | p x ≤ q x} := by
    rintro _ ⟨i,rfl⟩
    exact h i
  exact closure_minimal hsub (isClosed_le hp hq) (csInf_mem_closure (Set.range_nonempty f) hb)

theorem sharpInf (s t : ι → ℝ) {K b Δ : ℝ}
    (_hb : 0 ≤ b) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hs' : ∀ i, s i ≤ t i + b) (ht' : ∀ i, t i ≤ s i + b)
    (h : ∀ i, |t i ^ 2 - s i ^ 2 - b^2 + 2*Δ| ≤ K * s i ^ 2) :
    let R := sInf (Set.range s)
    let T := sInf (Set.range t)
    let e := T^2 - R^2 - b^2 + 2*Δ;
    -(K*R^2) - loss K R b ≤ e ∧ e ≤ K*R^2 := by
  intro R T e
  have hR : 0 ≤ R := le_csInf (Set.range_nonempty s) (by rintro _ ⟨i,rfl⟩; exact hs i)
  have hT : 0 ≤ T := le_csInf (Set.range_nonempty t) (by rintro _ ⟨i,rfl⟩; exact ht i)
  have rs (i) : R ≤ s i := csInf_le
    ⟨0, by rintro _ ⟨j,rfl⟩; exact hs j⟩ (Set.mem_range_self i)
  have rt (i) : T ≤ t i := csInf_le
    ⟨0, by rintro _ ⟨j,rfl⟩; exact ht j⟩ (Set.mem_range_self i)
  have triangle : R ≤ T+b :=
    passInf ht (p := fun _ => R) (q := fun z => z+b)
      (by fun_prop) (by fun_prop) (fun i => (rs i).trans (hs' i))
  have a : T^2 - (R+b)^2 - K*R^2 ≤ e := by
    have d : -(K*R^2) ≤ (R+b)^2 - R^2 - b^2 + 2*Δ := by
      apply passInf hs (p := fun z => -(K*z^2)) (q := fun z => (z+b)^2-z^2-b^2+2*Δ)
        (by fun_prop) (by fun_prop)
      intro i
      linarith only [(abs_le.mp (h i)).1, pow_le_pow_left₀ (ht i) (ht' i) 2]
    dsimp [e]
    linarith
  constructor
  · by_cases hk : K ≤ 1
    · refine envelope hR hT le_rfl triangle ?_ a
      have low : (1-K)*R^2 - R^2 ≤ T^2 - R^2 - b^2 + 2*Δ := by
        apply passInf ht (p := fun _ => (1-K)*R^2 - R^2)
          (q := fun z => z^2-R^2-b^2+2*Δ) (by fun_prop) (by fun_prop)
        intro i
        have sq := pow_le_pow_left₀ hR (rs i) 2
        linarith only [(abs_le.mp (h i)).1, mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr hk)]
      exact low
    · refine envelope hR hT triangle le_rfl ?_ a
      apply passInf ht (p := fun z => (1-K)*(z+b)^2 - R^2)
        (q := fun z => z^2-R^2-b^2+2*Δ) (by fun_prop) (by fun_prop)
      intro i
      have sq := pow_le_pow_left₀ (hs i) (hs' i) 2
      linarith only [(abs_le.mp (h i)).1, mul_le_mul_of_nonpos_left sq
        (sub_nonpos.mpr (le_of_not_ge hk))]
  · apply passInf hs (p := fun z => T^2-z^2-b^2+2*Δ)
      (q := fun z => K*z^2) (by fun_prop) (by fun_prop)
    intro i
    linarith only [(abs_le.mp (h i)).2, pow_le_pow_left₀ hT (rt i) 2]
end TransportAudit.Reference
