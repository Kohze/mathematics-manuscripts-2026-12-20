import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Terminal obstruction to a Gaussian optimum. The scaled Hessian, at
nonzero x, is the Hessian of ‖x‖^p / p multiplied by ‖x‖^(4-p). -/
noncomputable section
namespace TransportAudit.Hessian
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaled (p : ℝ) (x a : E) := ‖x‖^2 • a + ((p-2)*⟪x,a⟫_ℝ) • x

lemma at_perp {a w : E} (p : ℝ) (ho : ⟪w,a⟫_ℝ = 0) :
    scaled p w a = ‖w‖^2 • a := by
  simp [scaled, ho]

lemma transverse {a w : E} (p : ℝ) (ho : ⟪w,a⟫_ℝ = 0) :
    ⟪w, scaled p (a+w) a⟫_ℝ = (p-2) * ‖a‖^2 * ‖w‖^2 := by
  simp [scaled, inner_add_left, inner_add_right, real_inner_smul_right,
    ho]

/-- The images of just two points already exclude a common line. -/
theorem two_points {a w : E} (ha : a ≠ 0) (hw : w ≠ 0) (ho : ⟪w,a⟫_ℝ = 0)
    {p : ℝ} (hp : p ≠ 2) (v : E) :
    ¬ ((∃ t : ℝ, scaled p w a = t • v) ∧ (∃ s : ℝ, scaled p (a+w) a = s • v)) := by
  rintro ⟨⟨t,ht⟩,s,hs⟩
  rw [at_perp p ho] at ht
  have hn : t ≠ 0 := by
    intro he
    rw [he, zero_smul] at ht
    exact (smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) ha) ht
  have h := congrArg (fun z : E => ⟪w,z⟫_ℝ) ht
  simp only [real_inner_smul_right, ho, mul_zero] at h
  have hv := (mul_eq_zero.mp h.symm).resolve_left hn
  have hh := transverse p ho
  rw [hs, real_inner_smul_right, hv, mul_zero] at hh
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hp)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)) hh.symm

/-- A nonzero vector in a support containing an independent vector
cannot pass every parallelism test, for any proposed target direction. -/
theorem obstruction (M : Submodule ℝ E) {a : E} (ha : a ≠ 0) (haM : a ∈ M)
    (rank : ∃ b ∈ M, ∀ t : ℝ, b ≠ t • a) {p : ℝ} (hp : p ≠ 2) (v : E) :
    ¬ ∀ x ∈ M, x ≠ 0 → ∃ t : ℝ, scaled p x a = t • v := by
  obtain ⟨b,hb,hba⟩ := rank
  let c := ⟪b,a⟫_ℝ / ‖a‖^2
  let w := b - c • a
  have hw : w ≠ 0 := sub_ne_zero.mpr (hba c)
  have hwM : w ∈ M := M.sub_mem hb (M.smul_mem c haM)
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have ho : ⟪w,a⟫_ℝ = 0 := by
    dsimp [w,c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  have hsum : a+w ≠ 0 := by
    intro e
    have hh := congrArg (fun z : E => ⟪z,a⟫_ℝ) e
    simp [inner_add_left, ho, ha] at hh
  intro all
  exact two_points ha hw ho hp v ⟨all w hwM hw, all (a+w) (M.add_mem haM hwM) hsum⟩

end TransportAudit.Hessian
