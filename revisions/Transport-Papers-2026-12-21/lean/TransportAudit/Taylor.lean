import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact factor one half for a function with Lipschitz gradient. -/
noncomputable section
namespace TransportAudit.Reference
open scoped InnerProductSpace NNReal

private lemma oneSide {f d : ℝ → ℝ} {a : ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t)
    (hb : ∀ t, 0 ≤ t → d t ≤ a*t) :
    2*(f 1 - f 0) ≤ a := by
  let q := fun t => a*t^2 - 2*f t
  have dq (t : ℝ) : HasDerivAt q (a*(2*t) - 2*d t) t := by
    simpa [q] using! (((hasDerivAt_id' t).pow 2).const_mul a).sub ((hd t).const_mul 2)
  have diff : Differentiable ℝ q := fun t => (dq t).differentiableAt
  have m : MonotoneOn q (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) diff.continuous.continuousOn
      diff.differentiableOn
    intro t ht
    rw [(dq t).deriv]
    linarith only [hb t (interior_subset ht).1]
  have e := m (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num [q] at e
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → E} {φ : E → ℝ} {K : ℝ≥0}

theorem pointwise (grad : ∀ x, HasFDerivAt φ (innerSL ℝ (u x)) x)
    (lip : LipschitzWith K u) (x y : E) :
    |2*(φ y - φ x) - 2*⟪y-x,u x⟫_ℝ| ≤ (K : ℝ) * ‖y-x‖^2 := by
  let z := fun t : ℝ => x + t • (y-x)
  let f := fun t : ℝ => φ (z t) - t * ⟪y-x,u x⟫_ℝ
  let d := fun t : ℝ => ⟪u (z t) - u x,y-x⟫_ℝ
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have hz : HasDerivAt z (y-x) t := by
      simpa [z] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
    have h := ((grad (z t)).comp_hasDerivAt t hz).sub
      ((hasDerivAt_id' t).mul_const ⟪y-x,u x⟫_ℝ)
    simpa only [d, f, Function.comp_def, inner_sub_left, innerSL_apply_apply,
      real_inner_comm (y-x) (u x), one_mul] using! h
  have h (t : ℝ) (ht : 0 ≤ t) : |d t| ≤ (K : ℝ) * ‖y-x‖^2 * t := by
    calc |d t|
      _ ≤ ‖u (z t) - u x‖ * ‖y-x‖ := abs_real_inner_le_norm _ _
      _ ≤ (K : ℝ) * ‖z t - x‖ * ‖y-x‖ :=
        mul_le_mul_of_nonneg_right (lip.norm_sub_le _ _) (norm_nonneg _)
      _ = _ := by
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        ring
  have hi := oneSide hd (a := (K : ℝ)*‖y-x‖^2) (fun t ht => (abs_le.mp (h t ht)).2)
  have lo := oneSide (f := fun t => -f t) (d := fun t => -d t)
    (a := (K : ℝ)*‖y-x‖^2) (fun t => (hd t).neg)
    (fun t ht => neg_le.mp (abs_le.mp (h t ht)).1)
  have e₁ : z 1 = y := by simp [z]
  have e₀ : z 0 = x := by simp [z]
  simp only [f, e₁, e₀, one_mul, zero_mul] at hi lo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TransportAudit.Reference
