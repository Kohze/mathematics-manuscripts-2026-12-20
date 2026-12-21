import TransportAudit.GridWeights

noncomputable section
namespace TransportAudit.Grid

variable {d b : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Support reduction over a parameter cube of dimension d. The separation
assumption is needed only for sets of the d largest relevant sizes.
It says that no connected part of one region meets opposite faces. -/
theorem support_reduction (w : Weights ι d) (hw : ∀ i, Continuous (w i))
    (hn : ∀ x ∈ unit (Fin d), ∀ i, 0 ≤ w i x)
    (bound : ∀ x ∈ unit (Fin d), (active w x).card ≤ b+d)
    {ε : ℝ} (hε : 0 < ε)
    (sep : ∀ s : Finset ι, b < s.card → s.card ≤ b+d →
      ∀ D : Set (Space (Fin d)), IsPreconnected D → D ⊆ unit (Fin d) → D ⊆ region w ε s →
      ∀ i : Fin d, ∀ x ∈ D, ∀ y ∈ D, x i = 0 → y i ≠ 1) :
    ∃ x ∈ unit (Fin d), (active w x).card ≤ b := by
  by_contra! h
  let S := {s : Finset ι // b < s.card ∧ s.card ≤ b+d}
  let A := S × Space (Fin d)
  let col (a : A) : Fin d := ⟨a.1.val.card - b - 1, by
    have := a.1.property
    omega⟩
  let T (s : Finset ι) := clip ⁻¹' (region w ε s)
  let U (a : A) := connectedComponentIn (T a.1.val) a.2
  have ho : ∀ a, IsOpen (U a) :=
    fun a => ((region_open hw ε a.1.val).preimage clip_cont).connectedComponentIn
  have hc : unit (Fin d) ⊆ ⋃ a, U a := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨(⟨active w x,h x hx,bound x hx⟩,x),mem_connectedComponentIn ?_⟩
    change clip x ∈ region w ε (active w x)
    rw [clip_on hx]
    exact region_active hε _ (hn x hx)
  have he (a c : A) (ha : col a = col c) (x : Space (Fin d))
      (h1 : x ∈ U a) (h2 : x ∈ U c) : U a = U c := by
    have eq : a.1.val.card = c.1.val.card := by
      have hh := congrArg Fin.val ha
      change a.1.val.card - b - 1 = c.1.val.card - b - 1 at hh
      have h' := a.1.property
      have h'' := c.1.property
      omega
    have es : a.1.val = c.1.val :=
      region_eq (w:=w) (ε:=ε) (x := clip x) (show x ∈ T a.1.val from
        connectedComponentIn_subset _ _ h1) (show x ∈ T c.1.val from
        connectedComponentIn_subset _ _ h2) eq
    unfold U at *
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2, es]
  obtain ⟨a,⟨x,hx,h0⟩,⟨y,hy,h1⟩⟩ := colored_cover U col ho hc he
  let D := clip '' U a
  have hD : IsPreconnected D :=
    isPreconnected_connectedComponentIn.image _ clip_cont.continuousOn
  have hsub : D ⊆ unit (Fin d) := by
    rintro _ ⟨z,_,rfl⟩
    exact clip_mem _
  have hreg : D ⊆ region w ε a.1.val := by
    rintro _ ⟨z,hz,rfl⟩
    exact (show z ∈ T a.1.val from connectedComponentIn_subset _ _ hz)
  exact sep _ a.1.property.1 a.1.property.2 D hD hsub hreg (col a)
    _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
    (by simp [clip,h0]) (by simp [clip,h1])

end TransportAudit.Grid
