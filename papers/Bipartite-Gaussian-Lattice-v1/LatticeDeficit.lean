import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Topology
noncomputable section
namespace LatticeDeficit

theorem second (d k : ℝ) :
    ((k+1)*d)^2 - 2*(k*d)^2 + ((k-1)*d)^2 = 2*d^2 := by ring

theorem third (d k : ℝ) :
    ((k+1)*d)^3 - 2*(k*d)^3 + ((k-1)*d)^3 = 6*d^3*k := by ring

theorem fourth (d k : ℝ) :
    (((k+1)*d)^4-d^2*((k+1)*d)^2) - 2*((k*d)^4-d^2*(k*d)^2) +
      (((k-1)*d)^4-d^2*((k-1)*d)^2) = 12*d^4*k^2 := by ring

theorem deficit_cs (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h0 : Summable f) (h1 : Summable fun i : ℤ => (i:ℝ)*f i)
    (h2 : Summable fun i : ℤ => (i:ℝ)^2*f i) :
    (∑' i : ℤ, (i:ℝ)*f i)^2 ≤ (∑' i, f i)*(∑' i : ℤ, (i:ℝ)^2*f i) := by
  refine le_of_tendsto_of_tendsto (h1.hasSum.pow 2) (Tendsto.mul h0.hasSum h2.hasSum) ?_
  apply Eventually.of_forall
  intro s
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := f) (g := fun i : ℤ => (i:ℝ)^2*f i) (r := fun i : ℤ => (i:ℝ)*f i)
    (fun i _ => hf i) (fun i _ => mul_nonneg (sq_nonneg _) (hf i))
    (fun i _ => le_of_eq (by ring))

theorem skew_deficit (f : ℤ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h0 : Summable f) (h1 : Summable fun i : ℤ => (i:ℝ)*f i)
    (h2 : Summable fun i : ℤ => (i:ℝ)^2*f i)
    (d V K R : ℝ) (hd : 0 ≤ d)
    (hv : V-1 = 2*d*∑' i, f i)
    (hk : -K = 6*d^2*∑' i : ℤ, (i:ℝ)*f i)
    (hr : 12*d^3*(∑' i : ℤ, (i:ℝ)^2*f i) ≤ R) :
    K^2 ≤ 3/2*(V-1)*R := by
  have hh : 0 ≤ ∑' i, f i := tsum_nonneg hf
  rw [← neg_sq K, hk, hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  have h := mul_le_mul_of_nonneg_left (deficit_cs f hf h0 h1 h2)
    (by positivity : 0 ≤ 36*d^4)
  linarith only [h]

theorem bulk_gap (d D K : ℝ) (hd : 19/10 ≤ d) (hdD : d ≤ D)
    (hk : K^2 ≤ 36/5*(D-d)) :
    d/4 + K^2/(18*d) ≤ D/4 - (1/4-2/(5*d))*(D-d) := by
  have hp : 0 < d := by linarith
  have h : 0 ≤ D-d := sub_nonneg.mpr hdD
  field_simp
  nlinarith

theorem skew_identity (x y : ℝ) :
    (x+y)^3 + 3*(x+y)*(x-y)^2 = 4*(x^3+y^3) := by ring

theorem phase_bound (c L a b t K : ℝ)
    (hc : c ≤ L*(b-a)) (h : a ≤ b) (ht : t ≤ 1) (hk : 0 ≤ K)
    (hs : (1-t)*K*L ≤ t) :
    t*a + (1-t)*K*c ≤ t*b := by
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg (sub_nonneg.mpr ht) hk)
  have h2 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)
  linarith only [h1,h2]

#print axioms second
#print axioms third
#print axioms fourth
#print axioms deficit_cs
#print axioms skew_deficit
#print axioms bulk_gap
#print axioms skew_identity
#print axioms phase_bound
end LatticeDeficit
