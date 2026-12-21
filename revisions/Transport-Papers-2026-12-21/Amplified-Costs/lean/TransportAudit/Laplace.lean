import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict comparison of the two kernels at each pair of Laplace variables.
All parameters are real. No floating point arithmetic is used. -/
noncomputable section
namespace TransportAudit.Laplace
open Real Set

def R (α x : ℝ) := √(1 + α*x^2/(1+2*x))
def f (α x : ℝ) := (1+2*x)/x * (1-(R α x)⁻¹)

theorem radius_pos {α x : ℝ} (ha : 0 < α) (hx : 0 < x) : 0 < R α x := by
  unfold R
  positivity

theorem radius_sq {α x : ℝ} (ha : 0 < α) (hx : 0 < x) :
    (R α x)^2 = 1 + α*x^2/(1+2*x) := Real.sq_sqrt (by positivity)

theorem rationalize {α x : ℝ} (ha : 0 < α) (hx : 0 < x) :
    f α x = α*x / (R α x * (1+R α x)) := by
  have hr := radius_pos ha hx
  have e := radius_sq ha hx
  unfold f
  field_simp
  field_simp at e
  nlinarith

theorem difference {α x y : ℝ} (ha : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    y*(R α x)^2-x*(R α y)^2 =
      (y-x)*(1-α*x*y/((1+2*x)*(1+2*y))) := by
  rw [radius_sq ha hx, radius_sq ha hy]
  field_simp
  ring

theorem strict {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    StrictMonoOn (f α) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have h₁ := radius_pos ha hx
  have h₂ := radius_pos ha hy
  have hxy' : α*x*y / ((1+2*x)*(1+2*y)) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    have := mul_le_mul_of_nonneg_right ha' (show 0 ≤ x*y by positivity)
    nlinarith
  have hsq : x * (R α y)^2 < y * (R α x)^2 := by
    apply sub_pos.mp
    rw [difference ha hx hy]
    exact mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hxy')
  have hlin : x * R α y < y * R α x := by
    have hs : (x * R α y)^2 < (y * R α x)^2 := by
      calc
        _ = x * (x * (R α y)^2) := by ring
        _ < x * (y * (R α x)^2) := by gcongr
        _ < y * (y * (R α x)^2) := by gcongr
        _ = _ := by ring
    nlinarith [show 0 ≤ x * R α y by positivity, show 0 ≤ y * R α x by positivity]
  rw [rationalize ha hx, rationalize ha hy, div_lt_div_iff₀ (by positivity) (by positivity)]
  have he := mul_lt_mul_of_pos_left (add_lt_add hlin hsq) ha
  linarith

def kernel (a b s t : ℝ) :=
  a/(1+2*a*(s+t)) * (1 - (R (4*s*t/(s+t)^2) (b*(s+t)))⁻¹)

/-- Strict order of the Laplace kernels after factoring out the
common positive expression symmetric in a and b. -/
theorem smaller_first {a b s t : ℝ} (ha : 0 < a) (hab : a < b)
    (hs : 0 < s) (ht : 0 < t) : kernel b a s t < kernel a b s t := by
  have hb := ha.trans hab
  have hu : 0 < s+t := by positivity
  have hα : 4*s*t/(s+t)^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg (s-t)]
  have m := strict (by positivity) hα (show a*(s+t) ∈ Ioi (0 : ℝ) from mul_pos ha hu)
    (show b*(s+t) ∈ Ioi (0 : ℝ) from mul_pos hb hu) (mul_lt_mul_of_pos_right hab hu)
  unfold kernel
  unfold f at m
  rw [← mul_assoc 2 a (s+t), ← mul_assoc 2 b (s+t)] at m
  have h1 := radius_pos (show 0 < 4*s*t/(s+t)^2 by positivity) (mul_pos ha hu)
  have h2 := radius_pos (show 0 < 4*s*t/(s+t)^2 by positivity) (mul_pos hb hu)
  field_simp at m ⊢
  linarith

end TransportAudit.Laplace
