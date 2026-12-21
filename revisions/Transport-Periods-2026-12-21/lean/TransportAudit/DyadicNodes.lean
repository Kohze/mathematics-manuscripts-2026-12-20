import TransportAudit.DyadicReduction
import TransportAudit.FourNodes

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! Normalized reciprocal weights R and their reduction modulo 2. -/

structure Nodes (a : Fin 4 → K) : Prop where
  bound : ∀ i, ‖a i‖ ≤ 1
  separated : ∀ i j, i ≠ j → ‖a i-a j‖ = 1
  total : ‖∑ i, a i‖ = 1

def factor (a : Fin 4 → K) := -(3:K)*(∑ i, a i)

def exceptional (a : Fin 4 → K) (i : Fin 4) := slope a i / factor a

def offset (a : Fin 4 → K) := -tripleSum a / factor a

variable {a : Fin 4 → K}

omit [IsUltrametricDist K] in
lemma Nodes.inj (h : Nodes a) : Function.Injective a := by
  intro i j he
  by_contra hn
  exact normOfUnit (h.separated i j hn) (sub_eq_zero.mpr he)

lemma Nodes.shift (h : Nodes a) (ht : ‖(2:K)‖ < 1) {c : K} (hc : ‖c‖ ≤ 1) :
    Nodes (fun i => a i + c) := by
  refine ⟨fun i => addBound (h.bound i) hc, ?_, unitShift ht h.total hc⟩
  intro i j hij
  simpa only [add_sub_add_right_eq_sub] using h.separated i j hij

lemma factorUnit (h : Nodes a) (ht : ‖(2:K)‖ < 1) : ‖factor a‖ = 1 := by
  rw [factor, norm_mul, norm_neg, normThree ht, h.total, mul_one]

omit [IsUltrametricDist K] in
lemma slopeUnit (h : Nodes a) (i : Fin 4) : ‖slope a i‖ = 1 := by
  unfold slope
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  split
  · exact norm_one
  · exact h.separated _ _ ‹_›

lemma exceptionalUnit (h : Nodes a) (ht : ‖(2:K)‖ < 1) (i : Fin 4) :
    ‖exceptional a i‖ = 1 := by
  rw [exceptional, norm_div, factorUnit h ht, slopeUnit h, div_one]

lemma pairBound (h : Nodes a) : ‖pairSum a‖ ≤ 1 := by
  unfold pairSum
  repeat' first | apply addBound | exact prodBound (h.bound _) (h.bound _)

lemma offsetBound (h : Nodes a) (ht : ‖(2:K)‖ < 1) : ‖offset a‖ ≤ 1 := by
  rw [offset, norm_div, norm_neg, factorUnit h ht, div_one]
  unfold tripleSum
  repeat' first | apply addBound | exact prodBound (prodBound (h.bound _) (h.bound _)) (h.bound _)

lemma exceptionalApprox (h : Nodes a) (ht : ‖(2:K)‖ < 1) (i : Fin 4) :
    ‖exceptional a i - (a i ^ 2 + offset a)‖ ≤ ‖(2:K)‖ := by
  have he : exceptional a i - (a i ^ 2 + offset a) =
      (4*a i^3 + 2*pairSum a*a i) / factor a := by
    have hu := normOfUnit (factorUnit h ht)
    rw [exceptional, slopeExpand, offset]
    field_simp
    unfold factor
    ring
  rw [he, norm_div, factorUnit h ht, div_one]
  refine addBound (mulBound (normFour K) ?_) (mulBound (mulBound le_rfl (pairBound h)) (h.bound i))
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (h.bound i)

variable {d : Fin 4 → K}

def CloseOne (d : Fin 4 → K) : Prop := ∀ i, ‖d i - 1‖ ≤ ‖(2:K)‖

lemma CloseOne.unit (h : CloseOne d) (ht : ‖(2:K)‖ < 1) (i : Fin 4) :
    ‖d i‖ = 1 := unitPerturb norm_one ((h i).trans_lt ht)

lemma squareApprox (h : Nodes a) (ht : ‖(2:K)‖ < 1) (hd : CloseOne d)
    {A c : K} (hA : ‖A‖ ≤ 1) (hc : c^2 = offset a + A) (i : Fin 4) :
    ‖A*d i + exceptional a i - (a i+c)^2‖ ≤ ‖(2:K)‖ := by
  have hc' : ‖c‖ ≤ 1 := by
    have hc2 : ‖c‖^2 ≤ 1 := by
      rw [← norm_pow, hc]
      exact addBound (offsetBound h ht) hA
    nlinarith
  have he : A*d i + exceptional a i - (a i+c)^2 =
       (d i - 1)*A + (exceptional a i - (a i^2 + offset a)) - 2*a i*c := by
    linear_combination -hc
  rw [he]
  exact subBound (addBound (mulBound (hd i) hA) (exceptionalApprox h ht i))
    (mulBound (mulBound le_rfl (h.bound i)) hc')

omit [IsUltrametricDist K] in
lemma exceptionalMoments (h : Nodes a) (c : K) :
    (∑ i, (exceptional a i)⁻¹) = 0 ∧
    (∑ i, (exceptional a i)⁻¹*(a i+c)) = 0 ∧
    (∑ i, (exceptional a i)⁻¹*(a i+c)^2) = 0 := by
  have hi : Function.Injective (fun i => a i+c) :=
    fun _ _ he => h.inj (add_right_cancel he)
  have e0 := lagrange0 h.inj
  have e1 := lagrange1 hi
  have e2 := lagrange2 hi
  rw [slopeShift] at e1 e2
  simp only [exceptional, inv_div]
  simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum,
             e0, e1, e2, mul_zero, and_self]

lemma shiftedReciprocal (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    {c : K} (hc : ∀ i, ‖a i+c‖ = 1) :
    ‖∑ i, (exceptional a i)⁻¹*(a i+c)⁻¹‖ = 1 := by
  have hi : Function.Injective (fun i => a i+c) :=
    fun _ _ he => h.inj (add_right_cancel he)
  have he := reciprocalSlope hi (fun i => normOfUnit (hc i))
  rw [slopeShift] at he
  have hn := congrArg (fun x : K => ‖x‖) he
  simp only [norm_mul, norm_prod, norm_neg, norm_one, hc, Finset.prod_const_one, one_mul] at hn
  simp only [exceptional, inv_div]
  simp only [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, norm_mul,
             factorUnit h ht, one_mul]
  exact hn

end TransportAudit.Dyadic
