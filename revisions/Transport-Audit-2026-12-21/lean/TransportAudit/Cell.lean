import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic splitting for translation-invariant displacement classes.
    This is the static minimization step in Transport Arrays and Vector Cells. -/
noncomputable section
namespace TransportAudit.Cell
open MeasureTheory
open scoped InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure Ω}
    [IsProbabilityMeasure μ]

def second (μ : Measure Ω) (f : Ω → E) := ∫ x, ‖f x‖^2 ∂μ

def values (μ : Measure Ω) (S : Set (Ω → E)) (b : E) : Set ℝ :=
  {v | ∃ f ∈ S, (∫ x, f x ∂μ) = b ∧ second μ f = v}

theorem translate {f : Ω → E} (hf : Integrable f μ)
    (hq : Integrable (fun x => ‖f x‖^2) μ) (b : E) :
    second μ (fun x => b + f x) =
      ‖b‖^2 + 2 * ⟪b, ∫ x, f x ∂μ⟫_ℝ + second μ f := by
  have hi : Integrable (fun x => 2 * ⟪b,f x⟫_ℝ) μ :=
    (hf.const_inner b).const_mul 2
  unfold second
  simp_rw [norm_add_sq_real]
  have hi' : Integrable (fun x => ‖b‖^2 + 2 * ⟪b,f x⟫_ℝ) μ :=
    (integrable_const _).add hi
  rw [integral_add hi' hq, integral_add (integrable_const (‖b‖^2)) hi,
    integral_const_mul, integral_inner hf]
  simp

/-- No minimizing plan or closedness of S is required. The mean is prescribed. -/
theorem split (S : Set (Ω → E)) (b : E)
    (hne : S.Nonempty)
    (shift : ∀ f ∈ S, ∀ c : E, (fun x => c + f x) ∈ S)
    (fin : ∀ f ∈ S, Integrable f μ ∧ Integrable (fun x => ‖f x‖^2) μ) :
    sInf (values μ S b) = sInf (values μ S 0) + ‖b‖^2 := by
  have mean (f) (hf : f ∈ S) (c : E) :
      (∫ x, c + f x ∂μ) = c + ∫ x, f x ∂μ := by
    rw [integral_add (integrable_const c) (fin f hf).1]
    simp
  have ne (a : E) : (values μ S a).Nonempty := by
    obtain ⟨f, hf⟩ := hne
    let c := a - ∫ x, f x ∂μ
    exact ⟨_, _, shift f hf c, by rw [mean f hf]; exact sub_add_cancel _ _, rfl⟩
  have low (a : E) : BddBelow (values μ S a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, _, _, rfl⟩
    exact integral_nonneg (fun _ => sq_nonneg _)
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_csInf (ne 0)
    rintro _ ⟨f,hf,hm,rfl⟩
    have mem : second μ (fun x => b + f x) ∈ values μ S b :=
      ⟨_, shift f hf b, by rw [mean f hf, hm, add_zero], rfl⟩
    have h := csInf_le (low b) mem
    rw [translate (fin f hf).1 (fin f hf).2, hm, inner_zero_right] at h
    linarith
  · apply le_csInf (ne b)
    rintro _ ⟨f,hf,hm,rfl⟩
    have mem : second μ (fun x => -b + f x) ∈ values μ S 0 :=
      ⟨_, shift f hf (-b), by rw [mean f hf, hm, neg_add_cancel], rfl⟩
    have h := csInf_le (low 0) mem
    rw [translate (fin f hf).1 (fin f hf).2, hm, norm_neg, inner_neg_left,
      real_inner_self_eq_norm_sq] at h
    linarith

end TransportAudit.Cell
