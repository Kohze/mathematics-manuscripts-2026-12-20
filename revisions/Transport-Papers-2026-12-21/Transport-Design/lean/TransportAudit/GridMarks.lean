import TransportAudit.GridMass

noncomputable section
namespace TransportAudit.Grid

variable {X ξ : Type} [TopologicalSpace X] {D : Set X} {N : ℕ}

/-- An interval image forces a repeated mark from a finite palette. -/
lemma mark_twice (hd : IsPreconnected D) {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    {p : X → ℝ} (hp : ContinuousOn p D)
    (t : Fin (N+1) → ℝ) (ht : ∀ i, t i ∈ Set.Icc (p x) (p y))
    {s : Finset ξ} (hc : s.card ≤ N) (g : X → ξ) (hg : ∀ z ∈ D, g z ∈ s) :
    ∃ (i j : Fin (N+1)) (u v : X),
      i < j ∧ u ∈ D ∧ v ∈ D ∧ p u = t i ∧ p v = t j ∧ g u = g v := by
  have hits : ∀ i, ∃ z ∈ D, p z = t i :=
    fun i => hd.intermediate_value hx hy hp (ht i)
  choose z hz he using hits
  have card : s.card < (Finset.univ : Finset (Fin (N+1))).card := by simpa using Nat.lt_succ_of_le hc
  obtain ⟨i,_,j,_,hne,heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to card (f:=fun i => g (z i))
      (fun i _ => hg _ (hz i))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,z i,z j,h,hz i,hz j,he i,he j,heq⟩
  · exact ⟨j,i,z j,z i,h,hz j,hz i,he j,he i,heq.symm⟩

lemma geom_marks (hd : IsPreconnected D) {x y : X} (hx : x ∈ D) (hy : y ∈ D)
    {p : X → ℝ} (hp : ContinuousOn p D) (hx0 : 0 < p x)
    {r : ℝ} (hr : 1 ≤ r) (hy1 : p y = p x * r ^ N)
    {s : Finset ξ} (hc : s.card ≤ N) (g : X → ξ) (hg : ∀ z ∈ D, g z ∈ s)
    (hs : ∀ u ∈ D, ∀ v ∈ D, g u = g v → p v < p u * r) : False := by
  have ht (i : Fin (N+1)) : p x * r ^ i.val ∈ Set.Icc (p x) (p y) := by
    refine ⟨le_mul_of_one_le_right hx0.le (one_le_pow₀ hr), ?_⟩
    rw [hy1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.le_of_lt_succ i.isLt)) hx0.le
  obtain ⟨i,j,u,v,hij,hu,hv,hu0,hv0,he⟩ := mark_twice hd hx hy hp _ ht hc g hg
  have h := hs _ hu _ hv he
  rw [hu0,hv0,mul_assoc,← pow_succ] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (show i.val+1 ≤ j.val from hij)) hx0.le)

end TransportAudit.Grid
