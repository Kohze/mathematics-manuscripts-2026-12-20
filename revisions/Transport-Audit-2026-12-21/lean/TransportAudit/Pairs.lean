import TransportAudit.Sharp

/-! Exact distances for the extremizing probabilities, using the same infimum as sharpReference. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped ENNReal

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

def pair (x y : E) : Measure E := (2:ℝ≥0∞)⁻¹ • (Measure.dirac x + Measure.dirac y)

instance pairProb (x y : E) : IsProbabilityMeasure (pair x y) where
  measure_univ := by
    simp [pair, ENNReal.inv_two_add_inv_two]

lemma pair_map {T : E → F} (hT : Measurable T) (x y : E) :
    (pair x y).map T = pair (T x) (T y) := by
  rw [pair, Measure.map_smul _ hT.aemeasurable, Measure.map_add _ _ hT,
    Measure.map_dirac' hT,Measure.map_dirac' hT,pair]

lemma pair_integrable [MeasurableSingletonClass E] (x y : E) (f : E → ℝ) :
    Integrable f (pair x y) := by
  apply Integrable.smul_measure _ (by norm_num)
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

lemma pair_integral [MeasurableSingletonClass E] (x y : E) (f : E → ℝ) :
    (∫ z, f z ∂pair x y) = (f x + f y)/2 := by
  rw [pair, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  norm_num
  ring

lemma pair_ae (x y : ℝ) : ∀ᵐ z ∂pair x y, z = x ∨ z = y := by
  unfold pair
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  simp

lemma pair_L2 (x y : ℝ) : MemLp id 2 (pair x y) :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
    (pair_integrable _ _ _)

lemma paired (a b c d : ℝ) :
    pair (a,c) (b,d) ∈ Plans (pair a b) (pair c d) := by
  exact ⟨inferInstance,pair_map measurable_fst _ _,pair_map measurable_snd _ _⟩

theorem pair_distance {a b c d t : ℝ} (ht : 0 ≤ t)
    (h₁ : (c-a)^2 = t^2) (h₂ : (d-b)^2 = t^2)
    (h₃ : t^2 ≤ (d-a)^2) (h₄ : t^2 ≤ (c-b)^2) :
    W₂ (pair a b) (pair c d) = t := by
  let β : Plans (pair a b) (pair c d) := ⟨_,paired a b c d⟩
  have he : price β.val = t := by
    change Real.sqrt (∫ z, ‖step z‖^2 ∂pair (a,c) (b,d)) = t
    rw [pair_integral]
    simp only [step, Real.norm_eq_abs, sq_abs, h₁, h₂]
    rw [show (t^2+t^2)/2 = t^2 by ring,Real.sqrt_sq ht]
  apply le_antisymm
  · rw [← he]
    apply csInf_le _ (Set.mem_range_self β)
    exact ⟨0, by rintro _ ⟨π,rfl⟩; exact Real.sqrt_nonneg _⟩
  have : Nonempty (Plans (pair a b) (pair c d)) := ⟨β⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨π,rfl⟩
  obtain ⟨hp,hf,hs⟩ := π.property
  have f : MeasurePreserving Prod.fst π.val (pair a b) := ⟨measurable_fst,hf⟩
  have g : MeasurePreserving Prod.snd π.val (pair c d) := ⟨measurable_snd,hs⟩
  have hi : MemLp step 2 π.val :=
    ((pair_L2 c d).comp_measurePreserving g).sub ((pair_L2 a b).comp_measurePreserving f)
  have hlo : (∫ _z, t^2 ∂π.val) ≤ ∫ z, ‖step z‖^2 ∂π.val := by
    apply integral_mono_ae (integrable_const _) (sq_integrable hi)
    filter_upwards [f.quasiMeasurePreserving.ae (pair_ae a b),
      g.quasiMeasurePreserving.ae (pair_ae c d)] with z hz hz'
    simp only [step,Real.norm_eq_abs,sq_abs]
    rcases hz with h|h <;> rcases hz' with h'|h' <;> rw [h,h'] <;> linarith
  have hh : t^2 ≤ ∫ z, ‖step z‖^2 ∂π.val := by simpa using hlo
  exact (Real.le_sqrt ht (integral_nonneg (fun _ => sq_nonneg _))).mpr hh

theorem samePoint (a c : ℝ) :
    W₂ (pair a a) (pair c c) = |c-a| :=
  pair_distance (abs_nonneg _) (sq_abs _).symm (sq_abs _).symm (sq_abs _).le (sq_abs _).le

theorem radii {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    W₂ (pair a (-a)) (pair c (-c)) = |c-a| := by
  apply pair_distance (abs_nonneg _) (sq_abs _).symm
  · rw [sq_abs]; ring
  · rw [sq_abs]; nlinarith
  · rw [sq_abs]; nlinarith

end TransportAudit.Reference
