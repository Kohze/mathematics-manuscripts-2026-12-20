import TransportAudit.Split
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Return to the unscaled original integral and its true infimum.
The kernel J(t,(x,y),w) is evaluated at the rescaled allocation w:
the fresh component itself is sqrt(t) w. -/
noncomputable section
namespace TransportAudit.Derivative
open MeasureTheory Filter Topology Set TransportAudit.Harmonic TransportAudit.Allocation
  TransportAudit.Variation TransportAudit.Envelope

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {J F : Variation.Kernel} {B : Ω → ℝ} {t : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem forward (hb : Integrable B (μ.prod ν)) (eq : ∀ z w, J t z w = B z + t*F t z w)
    {p : ℝ} (hp : p ∈ costs μ ν F t) :
    (∫ z, B z ∂μ.prod ν) + t*p ∈ costs μ ν J t := by
  obtain ⟨w,hw,hf,rfl⟩ := hp
  have he : (fun z => J t z (w z)) = fun z => B z + t*F t z (w z) := by
    funext z; exact eq _ _
  refine ⟨w,hw,?_,?_⟩
  · rw [he]; exact hb.add (hf.const_mul t)
  · rw [he, integral_add hb (hf.const_mul t), integral_const_mul]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem backward (ht : 0 < t) (hb : Integrable B (μ.prod ν))
    (eq : ∀ z w, J t z w = B z + t*F t z w)
    {p : ℝ} (hp : p ∈ costs μ ν J t) :
    (p - ∫ z, B z ∂μ.prod ν)/t ∈ costs μ ν F t := by
  obtain ⟨w,hw,hf,rfl⟩ := hp
  have he : (fun z => F t z (w z)) = fun z => (J t z (w z)-B z)/t := by
    funext z
    rw [eq, add_sub_cancel_left, mul_div_cancel_left₀ _ ht.ne']
  refine ⟨w,hw,?_,?_⟩
  · rw [he]; exact (hf.sub hb).div_const _
  · rw [he, integral_div, integral_sub hf hb]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem slope_value (ht : 0 < t) (hb : Integrable B (μ.prod ν))
    (eq : ∀ z w, J t z w = B z + t*F t z w)
    (ne : (costs μ ν F t).Nonempty) (bd : BddBelow (costs μ ν F t)) :
    value μ ν F t = (value μ ν J t - ∫ z, B z ∂μ.prod ν)/t := by
  have hn : (costs μ ν J t).Nonempty := ⟨_,forward hb eq ne.choose_spec⟩
  have low : (∫ z, B z ∂μ.prod ν) + t*value μ ν F t ∈ lowerBounds (costs μ ν J t) := by
    intro p hp
    have hh := (le_div_iff₀ ht).mp (csInf_le bd (backward ht hb eq hp))
    unfold value
    linarith
  apply le_antisymm
  · apply (le_div_iff₀ ht).mpr
    have h := le_csInf hn low
    unfold value
    unfold value at h
    linarith
  apply le_csInf ne
  intro p hp
  apply (div_le_iff₀ ht).mpr
  have h := csInf_le ⟨_,low⟩ (forward hb eq hp)
  unfold value
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem baseline (hb : Integrable B (μ.prod ν)) (h0 : ∀ z w, J 0 z w = B z)
    {w : Ω → ℝ} (hw : Feasible μ ν w) :
    value μ ν J 0 = ∫ z, B z ∂μ.prod ν := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨w,hw,by simpa only [h0] using hb,by simp only [h0]⟩
  · rintro p ⟨u,_,_,rfl⟩
    simp only [h0, le_refl]

variable {R a : ℝ → ℝ} {c : ℝ} {P : Response} {g : Split.Baseline}

/-- A right derivative theorem for the infimum over all admissible
allocations, including those depending on the early observation. -/
theorem split_derivative (h : Curvature μ R) (u : UnitMoment ν)
    (s : Shape μ P R a c) (b : Split.Bounds μ ν P g R)
    (hb : Integrable B (μ.prod ν)) (h0 : ∀ z w, J 0 z w = B z)
    (eq : ∀ᶠ t in Positive, ∀ z w, J t z w = B z + t*Split.kernel P g t z w) :
    HasDerivWithinAt (value μ ν J) (H μ R - ∫ x, R x ∂μ) (Ioi 0) 0 := by
  have e := Split.expansion h s b
  have hval := baseline hb h0 (feasible h u)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)]
  refine (Split.derivative h u s b).congr' ?_
  obtain ⟨f,_,hd⟩ := dual_estimate h u e 0
  have pos : ∀ᶠ t in Positive, 0 < t := self_mem_nhdsWithin
  filter_upwards [eq,trial_mem h u e,hd,pos] with t he hp ht hp'
  rw [slope_def_field, sub_zero, hval]
  exact slope_value hp' hb he ⟨_,hp⟩ ⟨_,ht⟩

theorem split_improves (h : Curvature μ R) (u : UnitMoment ν)
    (s : Shape μ P R a c) (b : Split.Bounds μ ν P g R)
    (hb : Integrable B (μ.prod ν)) (h0 : ∀ z w, J 0 z w = B z)
    (eq : ∀ᶠ t in Positive, ∀ z w, J t z w = B z + t*Split.kernel P g t z w)
    (nc : ¬∃ r, R =ᵐ[μ] (fun _ => r)) :
    ∀ᶠ t in Positive, value μ ν J t < value μ ν J 0 := by
  have hd := split_derivative h u s b hb h0 eq
  have hn := strict h nc
  rw [minimum h] at hn
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)] at hd
  have pos : ∀ᶠ t in Positive, 0 < t := self_mem_nhdsWithin
  filter_upwards [hd.eventually (gt_mem_nhds hn),pos] with t ht hp
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul] at ht
  exact sub_neg.mp ht

end TransportAudit.Derivative
