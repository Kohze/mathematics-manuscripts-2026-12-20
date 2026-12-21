import TransportAudit.Cumulants

noncomputable section
namespace TransportAudit.Dyadic

variable {K : Type*} [Field K]

/-! The four-node interpolation identities. -/

def slope (a : Fin 4 → K) (i : Fin 4) :=
  ∏ j, if i = j then 1 else a i - a j

def pairSum (a : Fin 4 → K) : K :=
  a 0*a 1+a 0*a 2+a 0*a 3+a 1*a 2+a 1*a 3+a 2*a 3

def tripleSum (a : Fin 4 → K) : K :=
  a 0*a 1*a 2+a 0*a 1*a 3+a 0*a 2*a 3+a 1*a 2*a 3

lemma slopeShift (a : Fin 4 → K) (c : K) :
    slope (fun i => a i + c) = slope a := by
  funext i
  simp [slope]

lemma slopeExpand (a : Fin 4 → K) (i : Fin 4) :
    slope a i = 4*a i^3 - 3*(∑ j, a j)*a i^2 + 2*pairSum a*a i - tripleSum a := by
  fin_cases i <;> norm_num [slope,pairSum,tripleSum,Fin.prod_univ_four,
    Fin.sum_univ_four] <;> ring

lemma outsideProduct (a : Fin 4 → K) (i : Fin 4) (hi : a i ≠ 0) :
    (∏ j, a j) * (a i)⁻¹ = tripleSum a - pairSum a*a i +
        (∑ j, a j)*a i^2 - a i^3 := by
  rw [← div_eq_mul_inv, div_eq_iff hi]
  fin_cases i <;> simp only [pairSum,tripleSum,Fin.prod_univ_four,Fin.sum_univ_four] <;> ring!

lemma slopeNZ {a : Fin 4 → K} (ha : Function.Injective a) (i : Fin 4) :
    slope a i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (ha.ne ‹_›)

set_option maxHeartbeats 1300000 in
lemma fourInterpolate {a : Fin 4 → K} (ha : Function.Injective a)
    (b c d e : K) :
    ∑ i, (slope a i)⁻¹ * (b + c*a i + d*a i^2 + e*a i^3) = e := by
  have h01 := sub_ne_zero.mpr (ha.ne (show (0:Fin 4) ≠ 1 by decide))
  have h02 := sub_ne_zero.mpr (ha.ne (show (0:Fin 4) ≠ 2 by decide))
  have h03 := sub_ne_zero.mpr (ha.ne (show (0:Fin 4) ≠ 3 by decide))
  have h12 := sub_ne_zero.mpr (ha.ne (show (1:Fin 4) ≠ 2 by decide))
  have h13 := sub_ne_zero.mpr (ha.ne (show (1:Fin 4) ≠ 3 by decide))
  have h23 := sub_ne_zero.mpr (ha.ne (show (2:Fin 4) ≠ 3 by decide))
  norm_num [slope,Fin.sum_univ_four,Fin.prod_univ_four]
  rw [← neg_sub (a 0) (a 1), ← neg_sub (a 0) (a 2), ← neg_sub (a 0) (a 3),
      ← neg_sub (a 1) (a 2), ← neg_sub (a 1) (a 3), ← neg_sub (a 2) (a 3)]
  field_simp
  ring

lemma lagrange0 {a : Fin 4 → K} (ha : Function.Injective a) :
    ∑ i, (slope a i)⁻¹ = 0 := by
  simpa using fourInterpolate ha 1 0 0 0

lemma lagrange1 {a : Fin 4 → K} (ha : Function.Injective a) :
    ∑ i, (slope a i)⁻¹*a i = 0 := by
  simpa using fourInterpolate ha 0 1 0 0

lemma lagrange2 {a : Fin 4 → K} (ha : Function.Injective a) :
    ∑ i, (slope a i)⁻¹*a i^2 = 0 := by
  simpa using fourInterpolate ha 0 0 1 0

lemma reciprocalSlope {a : Fin 4 → K} (ha : Function.Injective a)
    (hu : ∀ i, a i ≠ 0) :
    (∏ j, a j) * (∑ i, (slope a i)⁻¹ * (a i)⁻¹) = -1 := by
  rw [Finset.mul_sum]
  convert fourInterpolate ha (tripleSum a) (-pairSum a) (∑ j, a j) (-1) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, outsideProduct a i (hu i)]
  ring

end TransportAudit.Dyadic
