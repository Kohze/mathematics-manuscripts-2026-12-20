import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Injectivity of the pentagon derivative once expressed in Fourier coordinates.
    The scalar field can in particular be the complex numbers. -/
namespace TransportAudit.Pentagon

variable {K : Type*} [Field K] [CharZero K]

def row (x y : K) := x^4 + y*x^3 + y^2*x^2 + y^3*x + y^4

theorem injective (z a : Fin 5 → K) (roots : ∀ i, z i ^ 5 = 1)
    (distinct : Function.Injective z)
    (mass : ∑ i, a i = 0)
    (first : (-3 : K)/8 * (∑ i, a i * z i) = 0)
    (negFirst : (-3 : K)/8 * (∑ i, a i * z i^4) = 0)
    (third : (1 : K)/8 * (∑ i, a i * z i^3) = 0)
    (negThird : (1 : K)/8 * (∑ i, a i * z i^2) = 0) :
    ∀ j, a j = 0 := by
  intro j
  have hz : z j ≠ 0 := by
    intro h
    have := roots j
    simp [h] at this
  have off (i) (h : i ≠ j) : row (z i) (z j) = 0 := by
    apply (mul_eq_zero.mp (show (z i - z j)*row (z i) (z j) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (distinct.ne h))
    calc (z i - z j)*row (z i) (z j) = z i^5 - z j^5 := by unfold row; ring
         _ = 0 := by rw [roots,roots,sub_self]
  have h₁ := (mul_eq_zero.mp first).resolve_left (by norm_num)
  have h₂ := (mul_eq_zero.mp negThird).resolve_left (by norm_num)
  have h₃ := (mul_eq_zero.mp third).resolve_left (by norm_num)
  have h₄ := (mul_eq_zero.mp negFirst).resolve_left (by norm_num)
  have h : (∑ i, a i * row (z i) (z j)) = 0 := by
    have expand (i) : a i * row (z i) (z j) = a i * z i^4 +
        z j * (a i * z i^3) + z j^2 * (a i * z i^2) +
        z j^3 * (a i * z i) + z j^4 * a i := by unfold row; ring
    simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, h₃, h₄, mass,
      mul_zero, add_zero]
  rw [Finset.sum_eq_single j] at h
  · have eq : row (z j) (z j) = 5 * z j ^ 4 := by unfold row; ring
    rw [eq] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero _ hz))
  · intro i _ hi
    rw [off i hi, mul_zero]
  · simp

end TransportAudit.Pentagon
