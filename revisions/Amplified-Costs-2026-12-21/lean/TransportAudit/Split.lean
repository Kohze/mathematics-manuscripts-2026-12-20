import TransportAudit.Envelope

/-! The derivative of the split infimum under analytic kernel hypotheses.
The proof constructs the minorants, proves the necessary compact control
and dominated convergence, and integrates the conditional constraint.
No Gaussian heat expansion is asserted here. -/
noncomputable section
namespace TransportAudit.Split
open MeasureTheory Filter Topology TransportAudit.Harmonic TransportAudit.Allocation
  TransportAudit.Conjugate TransportAudit.Variation TransportAudit.Envelope

abbrev Baseline := ℝ → ℝ → ℝ
def kernel (P : Response) (g : Baseline) : Variation.Kernel :=
  fun t z w => g t z.1 + P t z.1 w

/-- g(t,x) is the baseline difference quotient
[K(x,0,b-t)-K(x,0,b)]/t. The second bound is only needed on the
particular trial allocation. -/
structure Bounds (μ ν : Measure ℝ) (P : Response) (g : Baseline) (R : ℝ → ℝ) : Prop where
  baseline : Dominated (μ.prod ν) (fun t z => g t z.1) (fun z => -R z.1)
  meas : ∀ᶠ t in Positive,
      AEStronglyMeasurable (fun z => P t z.1 (trial μ R z)) (μ.prod ν)
  dom : ∃ f : Ω → ℝ, Integrable f (μ.prod ν) ∧
    ∀ᶠ t in Positive, ∀ᵐ z ∂(μ.prod ν), ‖P t z.1 (trial μ R z)‖ ≤ f z

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R a : ℝ → ℝ} {c : ℝ} {P : Response} {g : Baseline}

lemma local_limit {P : ℝ → ℝ → ℝ} {r : ℝ}
    (h : LocalExpansion P r) (w : ℝ) :
    Tendsto (fun t => P t w) Positive (𝓝 (r*w^2)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  filter_upwards [h (|w|+1) (by positivity) (ε/2) (by positivity)] with t ht
  rw [Real.dist_eq]
  exact (ht w (by linarith)).trans_lt (by linarith)

omit [IsProbabilityMeasure μ] in
lemma trial_bound (h : Curvature μ R) (s : Shape μ P R a c) (b : Bounds μ ν P g R) :
    Dominated (μ.prod ν)
      (fun t z => kernel P g t z (trial μ R z)) (Variation.upper μ R) := by
  constructor
  · filter_upwards [b.baseline.meas,b.meas] with t ht hm
    exact ht.add hm
  · obtain ⟨f,hf,hf'⟩ := b.baseline.dom
    obtain ⟨f',hi,hi'⟩ := b.dom
    refine ⟨f+f',hf.add hi,?_⟩
    filter_upwards [hf',hi'] with t ht hu
    filter_upwards [ht,hu] with z hz hv
    exact (norm_add_le _ _).trans (add_le_add hz hv)
  · filter_upwards [b.baseline.lim, Measure.quasiMeasurePreserving_fst.ae h.pos]
      with z hz hp
    have hh := hz.add (local_limit (s.taylor z.1) (trial μ R z))
    have he : -R z.1 + R z.1 * (trial μ R z)^2 = Variation.upper μ R z := by
      change 0 < R z.1 at hp
      unfold trial opt Variation.upper base
      field_simp
      ring
    rw [he] at hh
    exact hh

omit [IsProbabilityMeasure μ] in
theorem expansion (h : Curvature μ R) (s : Shape μ P R a c) (b : Bounds μ ν P g R) :
    Expansion μ ν R (kernel P g) := by
  refine ⟨trial_bound h s b,fun n => ?_⟩
  let d := fun (t : ℝ) (z : Ω) => g t z.1 - Envelope.price μ R P n t z
  have hd := Envelope.dominated (ν := ν) s h n
  refine ⟨d, ?_, ?_⟩
  · constructor
    · filter_upwards [b.baseline.meas,hd.meas] with t ht hp
      exact ht.sub hp
    · obtain ⟨f,hf,hf'⟩ := b.baseline.dom
      obtain ⟨f',hi,hi'⟩ := hd.dom
      refine ⟨f+f',hf.add hi,?_⟩
      filter_upwards [hf',hi'] with t ht hu
      filter_upwards [ht,hu] with z hz hv
      exact (norm_sub_le _ _).trans (add_le_add hz hv)
    · filter_upwards [b.baseline.lim,hd.lim] with z hz hp
      have hh := hz.sub hp
      have he : -R z.1 - base μ R (mass n) z = lowerLimit μ R n z := by
        unfold lowerLimit
        ring
      rw [he] at hh
      exact hh
  · filter_upwards [estimates s n] with t ht
    apply ae_of_all
    intro z w
    have he := (ht.2 z).1 w
    unfold slope at he
    unfold d kernel
    linarith

theorem derivative (h : Curvature μ R) (u : UnitMoment ν)
    (s : Shape μ P R a c) (b : Bounds μ ν P g R) :
    Tendsto (value μ ν (kernel P g)) Positive (𝓝 (H μ R - ∫ x, R x ∂μ)) :=
  first_variation h u (expansion h s b)

theorem improvement (h : Curvature μ R) (u : UnitMoment ν)
    (s : Shape μ P R a c) (b : Bounds μ ν P g R)
    (nc : ¬∃ r, R =ᵐ[μ] (fun _ => r)) :
    ∀ᶠ t in Positive, value μ ν (kernel P g) t < 0 :=
  cheaper h u (expansion h s b) nc

end TransportAudit.Split
