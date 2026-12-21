import TransportAudit.Wasserstein
import TransportAudit.Taylor

/-! The sharp two-sided inequality (29a) in Vector Cells. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {u : E → E} {φ : E → ℝ} {K : ℝ≥0}
    {σ ν : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem gradMem (hσ : MemLp id 2 σ) (lip : LipschitzWith K u) : MemLp u 2 σ := by
  have hc : LipschitzWith K (fun x => u x - u 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using lip.norm_sub_le x y
  have h := (hc.comp_memLp (by simp) hσ).add (memLp_const (u 0))
  convert h using 1
  funext x
  simp

omit [SecondCountableTopology E] in
private theorem potentialMem (hσ : MemLp id 2 σ) (grad : ∀ x, HasFDerivAt φ (innerSL ℝ (u x)) x)
    (lip : LipschitzWith K u) : Integrable φ σ := by
  have hc : Continuous φ := continuous_iff_continuousAt.mpr (fun x => (grad x).continuousAt)
  have hi : Integrable (fun x => |φ 0| + ‖x‖ * ‖u 0‖ + ((K : ℝ)/2)*‖x‖^2) σ :=
    ((integrable_const _).add ((hσ.integrable (by norm_num)).norm.mul_const _)).add
      ((sq_integrable hσ).const_mul _)
  apply hi.mono' hc.aestronglyMeasurable
  filter_upwards with x
  have ht := pointwise grad lip 0 x
  rw [sub_zero] at ht
  have h := abs_le.mp ht
  have h₀ := abs_le.mp (abs_real_inner_le_norm x (u 0))
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (φ 0)], by linarith [le_abs_self (φ 0)]⟩

/-- Here K is a nonnegative Lipschitz bound and grad identifies the Fréchet
    derivative with the real inner product against u. Both Wasserstein
    distances are infima over probability couplings of the indicated laws. -/
theorem sharpReference [StandardBorelSpace E]
    (hσ : MemLp id 2 σ) (hν : MemLp id 2 ν)
    (grad : ∀ x, HasFDerivAt φ (innerSL ℝ (u x)) x) (lip : LipschitzWith K u) :
    let R := W₂ σ ν
    let T := W₂ (σ.map (move u)) ν
    let b := rms σ u
    let Δ := (∫ y, φ y ∂ν) - ∫ x, φ x ∂σ
    let e := T^2 - R^2 - b^2 + 2*Δ;
    -((K : ℝ)*R^2) - loss K R b ≤ e ∧ e ≤ (K : ℝ)*R^2 :=
  wassersteinTaylor hσ hν lip.continuous.measurable (gradMem hσ lip)
    (potentialMem hσ grad lip) (potentialMem hν grad lip) (pointwise grad lip)

/-- The uniform estimate (29) from the earlier manuscript. -/
theorem referenceBound [StandardBorelSpace E]
    (hσ : MemLp id 2 σ) (hν : MemLp id 2 ν)
    (grad : ∀ x, HasFDerivAt φ (innerSL ℝ (u x)) x) (lip : LipschitzWith K u) :
    let R := W₂ σ ν
    let T := W₂ (σ.map (move u)) ν
    let b := rms σ u
    let Δ := (∫ y, φ y ∂ν) - ∫ x, φ x ∂σ
    |T^2 - R^2 - b^2 + 2*Δ| ≤ (K : ℝ)*(R+2*b)^2 := by
  intro R T b Δ
  have h := sharpReference hσ hν grad lip
  have hR : 0 ≤ R := by
    have ne : Nonempty (Plans σ ν) := ⟨⟨σ.prod ν, inferInstance, Measure.fst_prod, Measure.snd_prod⟩⟩
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨π,rfl⟩; exact Real.sqrt_nonneg _)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have bound : (K : ℝ)*R^2 ≤ (K : ℝ)*(R+2*b)^2 := by gcongr; linarith
  apply abs_le.mpr
  refine ⟨?_, le_trans h.2 bound⟩
  apply le_trans _ h.1
  change -((K : ℝ)*(R+2*b)^2) ≤ -((K : ℝ)*R^2) - loss K R b
  unfold loss
  split
  · linarith
  next hk =>
    have hK : 0 < (K : ℝ) := by linarith
    have h₀ : R-b ≤ max 0 (R+2*b/(K : ℝ)-b) :=
      le_trans (by linarith [div_nonneg (by linarith : 0 ≤ 2*b) hK.le]) (le_max_right _ _)
    have h₁ : R^2 - 2*R*b ≤ (max 0 (R+2*b/(K : ℝ)-b))^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h₀ hR,
        sq_nonneg (max 0 (R+2*b/(K : ℝ)-b) - R)]
    have h₂ : (R+2*b)^2 - R^2 ≤ (K : ℝ)*((R+2*b)^2-R^2) := by
      exact le_mul_of_one_le_left (by nlinarith) (by linarith)
    linarith [sq_nonneg b]

end TransportAudit.Reference
