import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Sharp reference-change inequalities for the lifted quadratic problem. -/
noncomputable section
namespace TransportAudit.Reference
open scoped InnerProductSpace

/-- The extra loss beyond the quadratic Taylor bound. -/
def loss (K R b : ℝ) :=
  if K ≤ 1 then 0 else (R+b)^2 - (max 0 (R + 2*b/K - b))^2

/-- The two lower estimates intersect at R + 2 b/K - b when this is positive. -/
theorem envelope {K R b t d e : ℝ}
    (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hd : R ≤ d) (hd' : d ≤ t+b)
    (h₁ : (1-K)*d^2 - R^2 ≤ e)
    (h₂ : t^2 - (R+b)^2 - K*R^2 ≤ e) :
    -(K*R^2) - loss K R b ≤ e := by
  unfold loss
  split
  next h =>
    have hsq : R^2 ≤ d^2 := by gcongr
    nlinarith only [h₁, mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr h)]
  next h =>
    set s := R + 2*b/K - b
    by_cases hst : s ≤ t
    · have hsq : (max 0 s)^2 ≤ t^2 := by
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le ht hst) 2
      linarith
    · have hts : t < s := lt_of_not_ge hst
      rw [max_eq_right (ht.trans hts.le)]
      have hsq : d^2 ≤ (s+b)^2 := by
        apply pow_le_pow_left₀ (hR.trans hd)
        linarith
      have hid : K*(s+b) = K*R + 2*b := by
        have hK' : 0 < K := by linarith
        dsimp [s]
        field_simp
        ring
      have heq : -(K*R^2) - ((R+b)^2 - s^2) = (1-K)*(s+b)^2 - R^2 := by
        linear_combination (s+b+R)*hid
      rw [heq]
      exact le_trans (sub_le_sub (mul_le_mul_of_nonpos_left hsq (by linarith : 1-K ≤ 0)) le_rfl) h₁

/-- D is a set of admissible lifted displacements, v is the perturbation.
    The two witnesses encode optimality before and after the change. The
    Taylor inequality is needed only for feasible pairs. -/
theorem sharp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {v x y : H} {K Δ : ℝ} (_hK : 0 ≤ K)
    (hx : x ∈ D) (hy : y ∈ D)
    (h₀ : ∀ z ∈ D, ‖x‖ ≤ ‖z‖) (h₁ : ∀ z ∈ D, ‖y-v‖ ≤ ‖z-v‖)
    (ht : ∀ z ∈ D, |2*Δ - 2*⟪z,v⟫_ℝ| ≤ K*‖z‖^2) :
    let R := ‖x‖
    let b := ‖v‖
    let e := ‖y-v‖^2 - R^2 - b^2 + 2*Δ;
    -(K*R^2) - loss K R b ≤ e ∧ e ≤ K*R^2 := by
  dsimp only
  have ha := abs_le.mp (ht x hx)
  have hc := abs_le.mp (ht y hy)
  have hd : ‖y‖ ≤ ‖y-v‖ + ‖v‖ := by
    simpa using norm_add_le (y-v) v
  have hi := neg_le_of_abs_le (abs_real_inner_le_norm x v)
  constructor
  · apply envelope (norm_nonneg x) (norm_nonneg (y-v)) (h₀ y hy) hd
    · linarith only [norm_sub_sq_real y v, hc.1]
    · linarith only [ha.1, hi]
  · have hs := pow_le_pow_left₀ (norm_nonneg _) (h₁ x hx) 2
    linarith only [hs, norm_sub_sq_real x v, ha.2]
end TransportAudit.Reference
