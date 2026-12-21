import TransportAudit.DyadicUnit

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The exact divided difference along the pencil of reciprocal weights. -/

variable {a d r : Fin 4 → K} {A c : K}

omit [IsUltrametricDist K] in
lemma rawIdentity {b : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (hR : ∀ i, exceptional a i ≠ 0)
    (he : ∀ i, r i = A*d i + exceptional a i)
    (f : ∑ i, (exceptional a i)⁻¹*b i = 0) :
    (∑ i, (r i)⁻¹ * b i) =
      -A * ∑ i, (exceptional a i)⁻¹ * (d i*((r i)⁻¹*b i)) := by
  rw [← sub_zero (∑ i, (r i)⁻¹ * b i), ← f, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_mul, inv_sub_inv (hr i) (hR i)]
  rw [show exceptional a i - r i = -(A*d i) by rw [he]; ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma coefficientFirst (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (hd : CloseOne d) (hr : ∀ i, ‖r i‖ = 1)
    (hs : ∀ i, Same (r i) ((a i+c)^2)) :
    ‖∑ i, (exceptional a i)⁻¹ * (d i*((r i)⁻¹*(a i+c)))‖ = 1 := by
  have hb (i) := twoSquare ((hs i).symm.one (hr i))
  refine (Same.sum ?_).one (shiftedReciprocal h ht hb)
  intro i
  have eq : Same ((r i)⁻¹*(a i+c)^2) 1 := by
    rw [Same,unitRatio (hr i)]
    exact hs i
  have invb : ‖(a i+c)⁻¹‖ ≤ 1 := by simp [hb]
  have g : Same ((r i)⁻¹*(a i+c)) (a i+c)⁻¹ := by
    have q := eq.mul (Same.refl (a i+c)⁻¹) (by simp) invb
    rwa [mul_assoc, sq (a i+c), mul_assoc, mul_inv_cancel₀ (normOfUnit (hb i)), mul_one,
      one_mul] at q
  have sm : Same (d i) 1 := (hd i).trans_lt ht
  have v := sm.mul g (by simp) invb
  rw [one_mul] at v
  exact (Same.refl _).mul v (by simp [exceptionalUnit h ht]) invb

lemma coefficientSecond (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (hd : CloseOne d) (hr : ∀ i, ‖r i‖ = 1)
    (hs : ∀ i, Same (r i) ((a i+c)^2)) :
    ‖∑ i, (exceptional a i)⁻¹ * (d i*((r i)⁻¹*(a i+c)^2))‖ < 1 := by
  refine (Same.sum ?_).lt (show ‖∑ i, (exceptional a i)⁻¹‖ < 1 by
    rw [(exceptionalMoments h c).1, norm_zero]; exact zero_lt_one)
  intro i
  have sm : Same (d i) 1 := (hd i).trans_lt ht
  have eq : Same ((r i)⁻¹*(a i+c)^2) 1 := by
    rw [Same,unitRatio (hr i)]
    exact hs i
  have v := sm.mul eq (by simp) (by simp)
  rw [one_mul] at v
  simpa only [mul_one] using (Same.refl (exceptional a i)⁻¹).mul v
    (by simp [exceptionalUnit h ht]) (by simp)

variable [CharZero K]

lemma noUnitPencil (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (hd : CloseOne d) (hr : ∀ i, ‖r i‖ = 1)
    (he : ∀ i, r i = A*d i + exceptional a i) (hA : ‖A‖ ≤ 1)
    (hc : c^2 = offset a + A) (hg : ZeroCumulants (fun i => (r i)⁻¹) a) : False := by
  obtain ⟨h0,h1,h2⟩ := exceptionalMoments h c
  have hAn : A ≠ 0 := by
    intro hn
    have hu := (show GaussianEq _ _ _ _ _ from hg).total
    apply hu
    simpa only [he,hn,zero_mul,zero_add] using h0
  have hb (i) : ‖r i-(a i+c)^2‖ ≤ ‖(2:K)‖ := by
    rw [he i]
    exact squareApprox h ht hd hA hc i
  have hs (i) : Same (r i) ((a i+c)^2) := (hb i).trans_lt ht
  have hc' : ‖c‖ ≤ 1 := by
    have te : ‖c‖^2 ≤ 1 := by
      rw [← norm_pow,hc]
      exact addBound (offsetBound h ht) hA
    nlinarith
  have hb' := h.shift ht hc'
  have r1 := rawIdentity (fun i => normOfUnit (hr i))
    (fun i => normOfUnit (exceptionalUnit h ht i)) he h1
  have r2 := rawIdentity (fun i => normOfUnit (hr i))
    (fun i => normOfUnit (exceptionalUnit h ht i)) he h2
  refine noExceptional (translate hg c) ht (unitRaw hb'.bound hr 1) (secondSmall hr hb)
    ?_ (thirdUnit hb' hr hs) (unitRaw hb'.bound hr 4)
  simp only [raw, pow_one, r2,r1,norm_mul,norm_neg,coefficientFirst h ht hd hr hs,mul_one]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hAn) (coefficientSecond h ht hd hr hs)

end TransportAudit.Dyadic
