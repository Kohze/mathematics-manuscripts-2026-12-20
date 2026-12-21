import TransportAudit.Quadratic
import TransportAudit.Infimum

/-! Quadratic Wasserstein distance and a reference perturbation with a
    pointwise Taylor bound. All measures are Borel measures. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

def step (z : E × E) := z.2 - z.1

def price (π : Measure (E × E)) := rms π step

def W₂ (σ ν : Measure E) := sInf (Set.range (fun π : Plans σ ν => price π.val))

theorem commonRange [StandardBorelSpace E] {σ ν : Measure E} [IsProbabilityMeasure σ]
    {T : E → E} (hT : Measurable T) :
    W₂ (σ.map T) ν =
      sInf (Set.range (fun π : Plans σ ν => price (π.val.map (change T)))) := by
  unfold W₂
  congr 1
  ext a
  constructor
  · rintro ⟨β, rfl⟩
    obtain ⟨π,hπ,he⟩ := liftPlan hT β.property
    exact ⟨⟨π,hπ⟩, congrArg price he⟩
  · rintro ⟨π,rfl⟩
    exact ⟨⟨_,push hT π.property⟩, rfl⟩

variable [BorelSpace E] [SecondCountableTopology E] [InnerProductSpace ℝ E]
    {σ ν : Measure E} {u : E → E} {φ : E → ℝ} {K : ℝ}

def move (u : E → E) (x : E) := x + u x

private theorem estimates {π : Measure (E × E)} (hπ : π ∈ Plans σ ν)
    (hσ : MemLp id 2 σ) (hν : MemLp id 2 ν)
    (hu : Measurable u) (hu' : MemLp u 2 σ)
    (ha : Integrable φ σ) (hb : Integrable φ ν)
    (ht : ∀ x y, |2*(φ y - φ x) - 2*⟪y-x,u x⟫_ℝ| ≤ K * ‖y-x‖^2) :
    let a := price π
    let b := rms σ u
    let c := price (π.map (change (move u)))
    let Δ := (∫ y, φ y ∂ν) - ∫ x, φ x ∂σ
    a ≤ c + b ∧ c ≤ a + b ∧ |c^2 - a^2 - b^2 + 2*Δ| ≤ K*a^2 := by
  obtain ⟨_,hf,hs⟩ := hπ
  have hfst : MeasurePreserving Prod.fst π σ := ⟨measurable_fst, hf⟩
  have hsnd : MeasurePreserving Prod.snd π ν := ⟨measurable_snd, hs⟩
  have f : MemLp step 2 π := (hν.comp_measurePreserving hsnd).sub (hσ.comp_measurePreserving hfst)
  have g : MemLp (u ∘ Prod.fst) 2 π := hu'.comp_measurePreserving hfst
  have h₀ : Integrable (φ ∘ Prod.fst) π := hfst.integrable_comp_of_integrable ha
  have h₁ : Integrable (φ ∘ Prod.snd) π := hsnd.integrable_comp_of_integrable hb
  have eu : rms σ u = rms π (u ∘ Prod.fst) := by
    unfold rms
    have hm := (sq_integrable hu').aestronglyMeasurable
    rw [← hfst.map_eq] at hm ⊢
    rw [integral_map measurable_fst.aemeasurable hm]
    rfl
  have ep : price (π.map (change (move u))) = rms π (step - u ∘ Prod.fst) := by
    have hT : Measurable (move u) := measurable_id.add hu
    have hc : Continuous (fun z : E × E => ‖step z‖^2) :=
      (continuous_snd.sub continuous_fst).norm.pow 2
    unfold price rms
    rw [integral_map_of_stronglyMeasurable (measurable_change hT) hc.stronglyMeasurable]
    simp only [step, change, move, Pi.sub_apply, Function.comp_apply, sub_add_eq_sub_sub]
  have eΔ : (∫ y, φ y ∂ν) - (∫ x, φ x ∂σ) = ∫ z, ((φ ∘ Prod.snd) - (φ ∘ Prod.fst) : E × E → ℝ) z ∂π := by
    have hsm := ha.aestronglyMeasurable
    have hnm := hb.aestronglyMeasurable
    rw [← hfst.map_eq] at hsm ⊢
    rw [← hsnd.map_eq] at hnm ⊢
    rw [integral_map measurable_snd.aemeasurable hnm,
      integral_map measurable_fst.aemeasurable hsm, integral_sub' h₁ h₀]
    rfl
  dsimp only
  rw [eu, ep, eΔ]
  exact ⟨(rms_triangle f g).1, (rms_triangle f g).2,
    integrateTaylor f g (h₁.sub h₀) (fun z => ht z.1 z.2)⟩

theorem wassersteinTaylor [StandardBorelSpace E] [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    (hσ : MemLp id 2 σ) (hν : MemLp id 2 ν)
    (hu : Measurable u) (hu' : MemLp u 2 σ)
    (ha : Integrable φ σ) (hb : Integrable φ ν)
    (ht : ∀ x y, |2*(φ y - φ x) - 2*⟪y-x,u x⟫_ℝ| ≤ K * ‖y-x‖^2) :
    let R := W₂ σ ν
    let T := W₂ (σ.map (move u)) ν
    let b := rms σ u
    let Δ := (∫ y, φ y ∂ν) - ∫ x, φ x ∂σ
    let e := T^2 - R^2 - b^2 + 2*Δ;
    -(K*R^2) - loss K R b ≤ e ∧ e ≤ K*R^2 := by
  have : Nonempty (Plans σ ν) := ⟨⟨σ.prod ν, inferInstance, Measure.fst_prod, Measure.snd_prod⟩⟩
  have hT : Measurable (move u) := measurable_id.add hu
  have en (π : Plans σ ν) := estimates π.property hσ hν hu hu' ha hb ht
  dsimp only
  rw [commonRange hT]
  exact sharpInf (fun π : Plans σ ν => price π.val)
    (fun π => price (π.val.map (change (move u)))) (Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun π => (en π).1) (fun π => (en π).2.1) (fun π => (en π).2.2)

end TransportAudit.Reference
