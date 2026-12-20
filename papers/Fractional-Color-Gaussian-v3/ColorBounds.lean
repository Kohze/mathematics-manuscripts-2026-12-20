import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace ColorBounds

theorem weighted_sq {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i)^2 ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, w i * (x i)^2) := by
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := w) (g := fun i => w i * (x i)^2) (r := fun i => w i * x i)
    hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))

theorem cover_bound {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (k : ℝ)
    (hk : ∑ i ∈ s, w i = k) (hx : k * (∑ i ∈ s, w i * (x i)^2) ≤ 1) :
    ∑ i ∈ s, w i * x i ≤ 1 := by
  have h := weighted_sq s w x hw
  rw [hk] at h
  nlinarith [sq_nonneg ((∑ i ∈ s, w i * x i) - 1)]

theorem phase_identity (a b : ℝ) :
    1 - (a^2 + b^2) = 2*(1-a) - ((a-1)^2 + b^2) := by ring

theorem resonance_budget {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, 0 ≤ v i) (h : ∑ i ∈ s, v i = 1)
    (b : ℝ) (hb : ∀ i ∈ s, v i ≤ b) :
    ∑ i ∈ s, (v i)^2 ≤ b := by
  calc
    _ ≤ ∑ i ∈ s, b * v i := by
      refine sum_le_sum ?_
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb i hi) (hv i hi)
    _ = b := by rw [← mul_sum, h, mul_one]

theorem cubic_budget (z B D : ℝ) (hz : z ≤ 1) (h : D ≤ B) :
    z * B + (1-z)*D ≤ B := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h)]

theorem centered_pair (a b : ℝ) : b*a + a*(-b) = 0 := by ring

theorem bern_variance (d t : ℝ) :
    t*(d*(1-t))^2 + (1-t)*(d*(-t))^2 = d^2*t*(1-t) := by ring

theorem bern_skew (d t : ℝ) :
    t*(d*(1-t))^3 + (1-t)*(d*(-t))^3 = d^2*t*(1-t)*d*(1-2*t) := by ring

theorem truncated_uniform (y : ℝ) (hy : 1/2 ≤ y) :
    1/4 + y^2 - (max (|y|-1/2) 0)^2 = y := by
  rw [abs_of_nonneg (by linarith : 0 ≤ y), max_eq_left (by linarith : 0 ≤ y-1/2)]
  ring

-- Vectors in the two results below already include their side weights.
theorem finite_minkowski {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (v : ι → κ → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hv : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ v i j) :
    (∑ j ∈ t, (∑ i ∈ s, v i j)^p)^(1/p) ≤
      ∑ i ∈ s, (∑ j ∈ t, (v i j)^p)^(1/p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 0 < p := by linarith
    simp [Real.zero_rpow hpos.ne', Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]
  | @insert a s ha ih =>
    have hvs : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ v i j :=
      fun i hi => hv i (mem_insert_of_mem hi)
    simp only [sum_insert ha]
    refine le_trans (Real.Lp_add_le_of_nonneg t (f := v a) (g := fun j => ∑ i ∈ s, v i j)
      hp (hv a (mem_insert_self _ _)) ?_) (add_le_add le_rfl (ih hvs))
    exact fun j hj => sum_nonneg (fun i hi => hvs i hi j hj)

theorem large_state_cap {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (v : ι → κ → ℝ) (w : ι → ℝ) (p a b : ℝ) (hp : 1 ≤ p)
    (hv : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ v i j)
    (hw : ∑ i ∈ s, w i ≤ 1) (hb : 0 ≤ b)
    (hcost : ∀ i ∈ s, (∑ j ∈ t, (v i j)^p)^(1/p) ≤ w i * max a b)
    (hlarge : a < (∑ j ∈ t, (∑ i ∈ s, v i j)^p)^(1/p)) :
    (∑ j ∈ t, (∑ i ∈ s, v i j)^p)^(1/p) ≤ b := by
  have h := (finite_minkowski s t v p hp hv).trans (sum_le_sum hcost)
  rw [← sum_mul] at h
  have m := h.trans (mul_le_mul_of_nonneg_right hw (hb.trans (le_max_right a b)))
  rw [one_mul] at m
  exact (le_max_iff.mp m).resolve_left (not_le.mpr hlarge)

theorem line_contact (x y : ℝ) : 2*x*y ≤ x^2 + y^2 := by
  nlinarith [sq_nonneg (x-y)]

theorem plateau_linear (b c k r d t a : ℝ)
    (hc : 0 ≤ c) (hb : c ≤ b) (hd : d ≤ a) (hk : k+r ≤ t+a)
    (ht : b*a ≤ (b-c)*t) :
    d*b+(k+r-d)*c ≤ b*t := by
  linarith only [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hk hc, ht]

theorem plateau_tangent (a t v z : ℝ) (hv : 0 ≤ v) (ha : a ≤ t*z) :
    a*v+t*(1-z*v) ≤ t := by
  linarith only [mul_le_mul_of_nonneg_right ha hv]

theorem cubic_strict (b c t : ℝ) (hc : 4/25 < c) (hb : b ≤ 11/36)
    (ht : 0 ≤ t) (ht2 : t^2 = 9/8) : b*t < (1+t)*c := by
  have ht' : t ≤ 107/100 := by nlinarith
  linarith only [ht', mul_le_mul_of_nonneg_right hb ht,
    mul_lt_mul_of_pos_left hc (by linarith : 0 < 1+t)]

end ColorBounds

#print axioms ColorBounds.weighted_sq
#print axioms ColorBounds.cover_bound
#print axioms ColorBounds.phase_identity
#print axioms ColorBounds.resonance_budget
#print axioms ColorBounds.cubic_budget
#print axioms ColorBounds.centered_pair
#print axioms ColorBounds.bern_variance
#print axioms ColorBounds.bern_skew
#print axioms ColorBounds.truncated_uniform
#print axioms ColorBounds.finite_minkowski
#print axioms ColorBounds.large_state_cap
#print axioms ColorBounds.line_contact
#print axioms ColorBounds.plateau_linear
#print axioms ColorBounds.plateau_tangent
#print axioms ColorBounds.cubic_strict
