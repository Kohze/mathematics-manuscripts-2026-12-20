import TransportAudit.Allocation

/-! A variational derivative theorem for conditional allocations.
F t (x,y) w is the difference quotient of the kernel at the allocation
sqrt(t) w. No optimizer or differentiability of the infimum is assumed.
The inputs are a dominated trial and dominated dual minorants, with
pointwise limits. -/
noncomputable section
namespace TransportAudit.Variation
open MeasureTheory Filter Topology TransportAudit.Harmonic TransportAudit.Allocation

abbrev Kernel := ℝ → Ω → ℝ → ℝ

structure Dominated (m : Measure Ω) (f : ℝ → Ω → ℝ) (g : Ω → ℝ) : Prop where
  meas : ∀ᶠ t in 𝓝[>] (0:ℝ), AEStronglyMeasurable (f t) m
  dom : ∃ b : Ω → ℝ, Integrable b m ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ z ∂m, ‖f t z‖ ≤ b z
  lim : ∀ᵐ z ∂m, Tendsto (fun t => f t z) (𝓝[>] 0) (𝓝 (g z))

theorem dominated_convergence {m : Measure Ω} {f : ℝ → Ω → ℝ} {g : Ω → ℝ}
    (h : Dominated m f g) :
    Tendsto (fun t => ∫ z, f t z ∂m) (𝓝[>] 0) (𝓝 (∫ z, g z ∂m)) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (f t) m := by
  obtain ⟨b,hb,h'⟩ := h.dom
  refine ⟨tendsto_integral_filter_of_dominated_convergence b h.meas h' hb h.lim, ?_⟩
  filter_upwards [h.meas, h'] with t ht hu
  exact hb.mono' ht hu

def upper (μ : Measure ℝ) (R : ℝ → ℝ) (z : Ω) :=
  base μ R (fun y => y^2) z - R z.1

def lowerLimit (μ : Measure ℝ) (R : ℝ → ℝ) (n : ℕ) (z : Ω) :=
  -base μ R (mass n) z - R z.1

def costs (μ ν : Measure ℝ) (F : Kernel) (t : ℝ) : Set ℝ :=
  {p | ∃ w : Ω → ℝ, Feasible μ ν w ∧ Integrable (fun z => F t z (w z)) (μ.prod ν) ∧
    (∫ z, F t z (w z) ∂μ.prod ν) = p}

def value (μ ν : Measure ℝ) (F : Kernel) (t : ℝ) := sInf (costs μ ν F t)

structure Expansion (μ ν : Measure ℝ) (R : ℝ → ℝ) (F : Kernel) : Prop where
  test : Dominated (μ.prod ν) (fun t z => F t z (trial μ R z)) (upper μ R)
  minorant : ∀ n : ℕ, ∃ d : ℝ → Ω → ℝ,
    Dominated (μ.prod ν) d (lowerLimit μ R n) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ z ∂(μ.prod ν), ∀ w : ℝ,
      d t z + 2 * H μ R * (cut n z.2 * w) ≤ F t z w

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ → ℝ} {F : Kernel}

theorem upper_mean (h : Curvature μ R) (u : UnitMoment ν) :
    (∫ z, upper μ R z ∂μ.prod ν) = variation μ R := by
  unfold upper
  rw [integral_sub (base_finite h u.second) (h.finite.comp_fst ν),
    base_value h, mean_value h, u.unit, mul_one, minimum h]

theorem lower_mean (h : Curvature μ R) (u : UnitMoment ν) (n : ℕ) :
    (∫ z, lowerLimit μ R n z ∂μ.prod ν) + 2 * H μ R * (∫ y, mass n y ∂ν) =
    H μ R * (∫ y, mass n y ∂ν) - ∫ x, R x ∂μ := by
  have hn : Integrable (fun z => -base μ R (mass n) z) (μ.prod ν) :=
    (base_finite h (mass_finite u n)).neg
  unfold lowerLimit
  rw [integral_sub hn (h.finite.comp_fst ν), integral_neg, base_value h, mean_value h]
  ring

theorem trial_mem (h : Curvature μ R) (u : UnitMoment ν) (e : Expansion μ ν R F) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ z, F t z (trial μ R z) ∂μ.prod ν) ∈ costs μ ν F t := by
  filter_upwards [(dominated_convergence e.test).2] with t ht
  exact ⟨trial μ R, feasible h u, ht, rfl⟩

theorem dual_estimate (h : Curvature μ R) (u : UnitMoment ν) (e : Expansion μ ν R F)
    (n : ℕ) :
    ∃ B : ℝ → ℝ,
      Tendsto B (𝓝[>] 0) (𝓝 (H μ R * (∫ y, mass n y ∂ν) - ∫ x, R x ∂μ)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ costs μ ν F t, B t ≤ p := by
  obtain ⟨d,hd,hmin⟩ := e.minorant n
  let c := 2 * H μ R
  let m := ∫ y, mass n y ∂ν
  refine ⟨fun t => (∫ z, d t z ∂μ.prod ν) + c*m, ?_, ?_⟩
  · rw [← lower_mean h u n]
    exact (dominated_convergence hd).1.add_const (c*m)
  filter_upwards [hmin, (dominated_convergence hd).2] with t ht hi
  rintro _ ⟨w,hw,hf,rfl⟩
  have hp := (scaled_finite n hw).const_mul c
  have hp' : Integrable (fun z => c * (cut n z.2 * w z)) (μ.prod ν) := hp
  have hl : (fun z => d t z + c * (cut n z.2 * w z)) ≤ᵐ[μ.prod ν]
      (fun z => F t z (w z)) := by
    filter_upwards [ht] with z hz
    exact hz (w z)
  have he := integral_mono_ae (hi.add hp') hf hl
  change (∫ z, d t z + c * (cut n z.2 * w z) ∂μ.prod ν) ≤ _ at he
  rw [integral_add hi hp', integral_const_mul, conditional_pairing n hw] at he
  exact he

/-- The order of the infimum and the derivative is justified even when
minimizers for the perturbed kernels are unavailable. -/
theorem first_variation (h : Curvature μ R) (u : UnitMoment ν) (e : Expansion μ ν R F) :
    Tendsto (value μ ν F) (𝓝[>] 0) (𝓝 (H μ R - ∫ x, R x ∂μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hc : Tendsto (fun n => H μ R * (∫ y, mass n y ∂ν) - ∫ x, R x ∂μ) atTop
        (𝓝 (H μ R - ∫ x, R x ∂μ)) := by
      simpa using ((mass_limit u).const_mul (H μ R)).sub_const (∫ x, R x ∂μ)
    obtain ⟨n,hn⟩ := (hc.eventually (lt_mem_nhds hl)).exists
    obtain ⟨B,hb,bd⟩ := dual_estimate h u e n
    filter_upwards [hb.eventually (lt_mem_nhds hn),bd,trial_mem h u e] with t ht hd hm
    exact ht.trans_le (le_csInf ⟨_,hm⟩ hd)
  · intro l hl
    obtain ⟨B,_,bd⟩ := dual_estimate h u e 0
    have hc := (dominated_convergence e.test).1
    rw [upper_mean h u, minimum h] at hc
    filter_upwards [hc.eventually (gt_mem_nhds hl),bd,trial_mem h u e] with t ht hd hm
    exact (csInf_le ⟨B t,hd⟩ hm).trans_lt ht

theorem cheaper (h : Curvature μ R) (u : UnitMoment ν) (e : Expansion μ ν R F)
    (nc : ¬∃ r, R =ᵐ[μ] (fun _ => r)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), value μ ν F t < 0 := by
  have hn := strict h nc
  rw [minimum h] at hn
  exact (first_variation h u e).eventually (gt_mem_nhds hn)

end TransportAudit.Variation
