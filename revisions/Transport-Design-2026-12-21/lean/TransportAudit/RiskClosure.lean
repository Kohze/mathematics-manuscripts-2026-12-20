import TransportAudit.RiskRange

noncomputable section
namespace TransportAudit.Risk

open Filter Topology

variable {X Θ : Type} {P : Θ → Law X} {J : Θ → ℝ} {μ : Law X} {R : ℝ}

/-- Pointwise approximation of a common finite base law at each prescribed
interior parameter suffices, even without any rate. -/
theorem from_approximation (hR : 0 < R) (hb : ∀ i, 0 ≤ J i ∧ J i ≤ R)
    (approx : ∀ a : ℝ, 0<a → a<R → ∃ f : ℕ → Θ, (∀ n, J (f n) = a) ∧
      ∀ x ∈ μ.sites, Tendsto (fun n => (P (f n)).wt x) atTop (𝓝 (μ.wt x))) :
    RangeModel P J μ R := by
  refine ⟨hR,hb,?_⟩
  intro t ht ht'
  have one (a : ℝ) (ha : 0<a) (ha' : a<R) :
      ∃ i, J i=a ∧ ∀ x ∈ μ.sites, t*μ.wt x ≤ (P i).wt x := by
    obtain ⟨f,hf,hw⟩ := approx a ha ha'
    have h : ∀ᶠ n in atTop, ∀ x ∈ μ.sites, t*μ.wt x ≤ (P (f n)).wt x := by
      apply (eventually_all_finset μ.sites).mpr
      intro x hx
      rcases (μ.pos x).eq_or_lt with he | hp
      · exact Eventually.of_forall fun n => by rw [← he,mul_zero]; exact (P _).pos _
      · exact (hw x hx).eventually (eventually_ge_nhds (mul_lt_of_lt_one_left hp ht'))
    obtain ⟨n,hn⟩ := h.exists
    exact ⟨f n,hf n,hn⟩
  obtain ⟨i,hi,hi'⟩ := one ((1-t)*R/2) (by nlinarith) (by nlinarith)
  obtain ⟨j,hj,hj'⟩ := one ((1+t)*R/2) (by nlinarith) (by nlinarith)
  exact ⟨i,j,by rw [hi,hj]; linarith,hi',hj'⟩

theorem finite_sample (h : RangeModel P J μ R) (n : ℕ) :
    IsLeast (attainable P J n (fun a z => |a-z|)) (R/2) ∧
    IsLeast (attainable P J n (fun a z => (a-z)^2)) (R^2/4) :=
  ⟨absolute h n,squared h n⟩

end TransportAudit.Risk
