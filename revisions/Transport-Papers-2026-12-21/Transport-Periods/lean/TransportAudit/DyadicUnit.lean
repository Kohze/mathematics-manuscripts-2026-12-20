import TransportAudit.DyadicNodes
import TransportAudit.DyadicBalance

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! Normalized moments when the reciprocal weights are all units. -/

variable {a r : Fin 4 → K}

omit [IsUltrametricDist K] in
lemma unitRatio {x y : K} (hx : ‖x‖ = 1) : ‖x⁻¹*y-1‖ = ‖x-y‖ := by
  rw [show x⁻¹*y-1=x⁻¹*(y-x) by rw [mul_sub, inv_mul_cancel₀ (normOfUnit hx)]]
  rw [norm_mul, norm_inv, hx, inv_one, one_mul, norm_sub_rev]

lemma unitRaw (ha : ∀ i, ‖a i‖ ≤ 1) (hr : ∀ i, ‖r i‖ = 1) (n : ℕ) :
    ‖raw (fun i => (r i)⁻¹) a n‖ ≤ 1 := by
  apply sumBound
  intro i
  exact prodBound (by simp [hr]) (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))

lemma thirdUnit (ha : Nodes a) (hr : ∀ i, ‖r i‖ = 1)
    (h : ∀ i, Same (r i) (a i ^ 2)) : ‖raw (fun i => (r i)⁻¹) a 3‖ = 1 := by
  refine Same.one (Same.sum ?_) ha.total
  intro i
  have he : Same ((r i)⁻¹*a i^2) 1 := by
    rw [Same, unitRatio (hr i)]
    exact h i
  have hx := he.mul (Same.refl (a i)) (by simp) (ha.bound i)
  rwa [one_mul, mul_assoc, ← pow_succ] at hx

lemma secondSmall (hr : ∀ i, ‖r i‖ = 1)
    (h : ∀ i, ‖r i-a i^2‖ ≤ ‖(2:K)‖) :
    ‖raw (fun i => (r i)⁻¹) a 2‖ ≤ ‖(2:K)‖ := by
  have he : ‖∑ i, ((r i)⁻¹*a i^2-1)‖ ≤ ‖(2:K)‖ := by
    apply sumBound
    intro i
    rw [unitRatio (hr i)]
    exact h i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat,mul_one] at he
  simpa only [sub_add_cancel, raw] using addBound he (normFour K)

lemma constWeights (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (hr : ∀ i, Same (r i) 1) (hg : ZeroCumulants (fun i => (r i)⁻¹) a) : False := by
  have hr' (i) := (hr i).one norm_one
  have hi (i) : Same (r i)⁻¹ 1 := by simpa using (hr i).inv norm_one
  have hx : ‖∑ i, (r i)⁻¹‖ < 1 := by
    refine (Same.sum hi).lt ?_
    simpa using (normFour K).trans_lt ht
  have hs : ‖∑ i, a i^2‖ = 1 := by
    have hh : Same ((∑ i, a i)^2) (∑ i, (a i)^2) := (sumSquares h.bound).trans_lt ht
    exact hh.symm.one (by simp [norm_pow,h.total])
  have hy : ‖raw (fun i => (r i)⁻¹) a 1‖ = 1 := by
    refine (Same.sum ?_).one h.total
    intro i
    simpa using (hi i).mul (Same.refl (a i)) (by simp) (h.bound i)
  have hz : ‖raw (fun i => (r i)⁻¹) a 2‖ = 1 := by
    refine (Same.sum ?_).one hs
    intro i
    simpa using (hi i).mul (Same.refl (a i ^ 2)) (by simp)
      (by rw [sq]; exact prodBound (h.bound i) (h.bound i))
  exact noConstant hg ht hx hy hz (unitRaw h.bound hr' _) (unitRaw h.bound hr' _)

end TransportAudit.Dyadic
