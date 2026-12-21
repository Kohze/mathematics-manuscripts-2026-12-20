import TransportAudit.Variation
import TransportAudit.Conjugate

/-! Construction of the dual tests for the splitting theorem. Local uniform
Taylor control and a single global growth estimate give the lower
variation, even for unbounded allocation functions. -/
noncomputable section
namespace TransportAudit.Envelope
open MeasureTheory Filter Topology TransportAudit.Harmonic TransportAudit.Allocation
  TransportAudit.Conjugate TransportAudit.Variation
open scoped Real

theorem dual_countable {P : ℝ → ℝ} {l : ℝ} (hc : Continuous P)
    (hu : ∀ w, 2*l*w-P w ≤ dual P l) :
    dual P l = ⨆ w : ℚ, 2*l*(w:ℝ)-P w := by
  let f (w : ℝ) := 2*l*w-P w
  have hb : BddAbove (Set.range (fun w : ℚ => f w)) := by
    refine ⟨dual P l,?_⟩
    rintro _ ⟨w,rfl⟩
    exact hu _
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w,rfl⟩
    have hf : Continuous f := (continuous_const.mul continuous_id).sub hc
    exact Rat.denseRange_cast.induction_on (p := fun v : ℝ => f v ≤ ⨆ w : ℚ, f w)
      w (isClosed_le hf continuous_const) (fun q => le_ciSup hb q)
  exact ciSup_le (fun q => hu _)

theorem dual_measurable (P : ℝ → ℝ → ℝ) (l : ℝ → ℝ)
    (mc : ∀ x, Continuous (P x)) (mp : ∀ w, Measurable (fun x => P x w))
    (ml : Measurable l) (hu : ∀ x y w, 2*l y*w-P x w ≤ dual (P x) (l y)) :
    Measurable (fun z : Ω => dual (P z.1) (l z.2)) := by
  have e : (fun z : Ω => dual (P z.1) (l z.2)) =
      (fun z : Ω => ⨆ w : ℚ, 2*l z.2*(w:ℝ)-P z.1 w) := by
    funext z
    exact dual_countable (mc _) (hu _ _)
  rw [e]
  apply Measurable.iSup
  intro w
  exact ((measurable_const.mul (ml.comp measurable_snd)).mul measurable_const).sub
    ((mp _).comp measurable_fst)

abbrev Positive := 𝓝[>] (0:ℝ)
abbrev Response := ℝ → ℝ → ℝ → ℝ

/-- At time t, P(t,x,w) is [K(x,sqrt(t)w,b-t)-K(x,0,b-t)] / t.
The positive function a may be 1+|x|. -/
structure Shape (μ : Measure ℝ) (P : Response) (R a : ℝ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  size : ∀ x, 0 < a x
  finite : Integrable a μ
  continuous : ∀ᶠ t in Positive, ∀ x, Continuous (P t x)
  measurable : ∀ᶠ t in Positive, ∀ w, Measurable (fun x => P t x w)
  growth : ∀ᶠ t in Positive, ∀ x, Growth (P t x) (a x) c t
  taylor : ∀ x, LocalExpansion (fun t => P t x) (R x)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R a : ℝ → ℝ} {c : ℝ} {P : Response}

def slope (μ : Measure ℝ) (R : ℝ → ℝ) (n : ℕ) (y : ℝ) := H μ R * cut n y
def ceiling (μ : Measure ℝ) (R : ℝ → ℝ) (n : ℕ) := |H μ R| * n + 1

omit [IsProbabilityMeasure μ] in
lemma cap (μ : Measure ℝ) (R : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    |slope μ R n y| ≤ ceiling μ R n := by
  have h := cut_bounded n y
  rw [Real.norm_eq_abs] at h
  rw [slope, abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)

def price (μ : Measure ℝ) (R : ℝ → ℝ) (P : Response) (n : ℕ) (t : ℝ) (z : Ω) :=
  dual (P t z.1) (slope μ R n z.2)

omit [IsProbabilityMeasure μ] in
theorem estimates (s : Shape μ P R a c) (n : ℕ) :
    ∀ᶠ t in Positive, Measurable (price μ R P n t) ∧
      ∀ z : Ω, (∀ w, 2*slope μ R n z.2*w - P t z.1 w ≤ price μ R P n t z) ∧
        ‖price μ R P n t z‖ ≤ 8*(ceiling μ R n)^2/c*a z.1 := by
  have hh : 0 < ceiling μ R n := by unfold ceiling; positivity
  filter_upwards [s.continuous, s.measurable, s.growth, small_time s.pos (ceiling μ R n)]
    with t hc hm hg ht
  have hd (x y : ℝ) := control (s.size x) s.pos hh ht (cap μ R n y) (hg x)
  refine ⟨dual_measurable _ _ hc hm ?_ (fun x y => (hd x y).1),fun z => hd z.1 z.2⟩
  exact measurable_const.mul (cut_measurable n)

omit [IsProbabilityMeasure μ] in
theorem dominated (s : Shape μ P R a c) (h : Curvature μ R) (n : ℕ) :
    Dominated (μ.prod ν) (price μ R P n) (base μ R (mass n)) := by
  constructor
  · exact (estimates s n).mono (fun t ht => ht.1.aestronglyMeasurable)
  · refine ⟨_,(s.finite.comp_fst ν).const_mul (8*(ceiling μ R n)^2/c),?_⟩
    filter_upwards [estimates s n] with t ht
    exact ae_of_all _ (fun z => (ht.2 z).2)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.pos] with z hz
    have hg : ∀ᶠ t in Positive, Growth (P t z.1) (a z.1) c t :=
      s.growth.mono (fun _ hu => hu _)
    have hh := Conjugate.limit (P := fun t => P t z.1) (s.size z.1) s.pos hz hg
      (s.taylor z.1) (slope μ R n z.2)
    have he : (slope μ R n z.2)^2 / R z.1 = base μ R (mass n) z := by
      rw [slope, mul_pow, cut_sq, base]
      ring
    rw [he] at hh
    exact hh

end TransportAudit.Envelope
