import TransportAudit.Lifting
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic transport on actual probability measures, using the Bochner integral. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped InnerProductSpace

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω]

def rms (μ : Measure Ω) (f : Ω → E) : ℝ := Real.sqrt (∫ x, ‖f x‖^2 ∂μ)

omit [InnerProductSpace ℝ E] in
lemma rms_sq (μ : Measure Ω) (f : Ω → E) :
    rms μ f ^ 2 = ∫ x, ‖f x‖^2 ∂μ :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

lemma rms_eq {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    rms μ f = ‖hf.toLp f‖ := by
  have he : ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  unfold rms
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem rms_triangle {μ : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    rms μ f ≤ rms μ (f-g) + rms μ g ∧ rms μ (f-g) ≤ rms μ f + rms μ g := by
  rw [rms_eq hf, rms_eq (hf.sub hg), rms_eq hg, hf.toLp_sub hg]
  exact ⟨by simpa using norm_add_le (hf.toLp f - hg.toLp g) (hg.toLp g), norm_sub_le _ _⟩

omit [InnerProductSpace ℝ E] in
lemma sq_integrable {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Integrate a pointwise first-order remainder in the original coordinates. -/
theorem integrateTaylor {μ : Measure Ω} {f g : Ω → E} {a : Ω → ℝ} {K : ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (ha : Integrable a μ)
    (ht : ∀ x, |2*a x - 2*⟪f x,g x⟫_ℝ| ≤ K * ‖f x‖^2) :
    |rms μ (f-g)^2 - rms μ f^2 - rms μ g^2 + 2*(∫ x, a x ∂μ)| ≤ K * rms μ f^2 := by
  have hi := sq_integrable hf
  have hj := sq_integrable hg
  have hk := sq_integrable (hf.sub hg)
  let r := fun x => ‖(f-g) x‖^2 - ‖f x‖^2 - ‖g x‖^2 + 2*a x
  have hr : Integrable r μ := ((hk.sub hi).sub hj).add (ha.const_mul 2)
  have he : (∫ x, r x ∂μ) = rms μ (f-g)^2 - rms μ f^2 - rms μ g^2 + 2*(∫ x, a x ∂μ) := by
    simp only [r, rms_sq]
    rw [integral_add (by exact (hk.sub hi).sub hj) (ha.const_mul 2),
      integral_sub (by exact hk.sub hi) hj, integral_sub hk hi, integral_const_mul]
  rw [← he, rms_sq, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono hr.abs (hi.const_mul K) ?_)
  intro x
  change |r x| ≤ K * ‖f x‖^2
  have eq : r x = 2*a x - 2*⟪f x,g x⟫_ℝ := by
    simp only [r, Pi.sub_apply, norm_sub_sq_real]
    ring
  rw [eq]
  exact ht x

end TransportAudit.Reference
