import TransportAudit.DyadicCore

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! Congruence modulo the maximal ideal is kept distinct from divisibility by 2. -/

def Same (x y : K) : Prop := ‖x - y‖ < 1

omit [IsUltrametricDist K] in
lemma Same.refl (x : K) : Same x x := by simp [Same]

omit [IsUltrametricDist K] in
lemma Same.symm {x y : K} (h : Same x y) : Same y x := by
  unfold Same at *
  rwa [norm_sub_rev]

lemma Same.trans {x y z : K} (a : Same x y) (b : Same y z) : Same x z := by
  unfold Same at *
  rw [show x-z=x-y+(y-z) by ring]
  exact addStrict a b

lemma Same.one {x y : K} (h : Same x y) (hy : ‖y‖ = 1) : ‖x‖ = 1 :=
  unitPerturb hy h

lemma Same.lt {x y : K} (h : Same x y) (hy : ‖y‖ < 1) : ‖x‖ < 1 := by
  simpa only [sub_add_cancel] using addStrict (show ‖x-y‖ < 1 from h) hy

lemma Same.le {x y : K} (h : Same x y) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  simpa only [sub_add_cancel] using addBound (show ‖x-y‖ < 1 from h).le hy

lemma Same.add {x y a b : K} (h : Same x y) (g : Same a b) : Same (x+a) (y+b) := by
  unfold Same at *
  rw [show x+a-(y+b)=x-y+(a-b) by ring]
  exact addStrict h g

lemma Same.sub {x y a b : K} (h : Same x y) (g : Same a b) : Same (x-a) (y-b) := by
  unfold Same at *
  rw [show x-a-(y-b)=x-y-(a-b) by ring]
  exact subStrict h g

lemma Same.mul {x y a b : K} (h : Same x y) (g : Same a b)
    (hy : ‖y‖ ≤ 1) (hb : ‖b‖ ≤ 1) : Same (x*a) (y*b) := by
  have ha := g.le hb
  unfold Same at *
  rw [show x*a-y*b=(x-y)*a+(a-b)*y by ring]
  exact addStrict (smallMul h ha) (smallMul g hy)

lemma Same.pow {x y : K} (h : Same x y) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    Same (x^j) (y^j) := by
  induction j with
  | zero => simp [Same.refl]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) hy

lemma Same.inv {x y : K} (h : Same x y) (hy : ‖y‖ = 1) : Same x⁻¹ y⁻¹ := by
  have hx := h.one hy
  unfold Same at *
  rwa [inv_sub_inv (normOfUnit hx) (normOfUnit hy), norm_div, norm_mul, hx, hy,
    mul_one, div_one, norm_sub_rev]

lemma Same.sum {a b : Fin 4 → K} (h : ∀ i, Same (a i) (b i)) :
    Same (∑ i, a i) (∑ i, b i) := by
  unfold Same at *
  rw [← Finset.sum_sub_distrib]
  exact sumStrict h

omit [IsUltrametricDist K] in
lemma Same.zero {x : K} (h : ‖x‖ < 1) : Same x 0 := by
  rwa [Same, sub_zero]

lemma unitShift {a : Fin 4 → K} (h : ‖(2:K)‖ < 1)
    (h1 : ‖∑ i, a i‖ = 1) {c : K} (hc : ‖c‖ ≤ 1) :
    ‖∑ i, (a i+c)‖ = 1 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  exact (largePlus ((mulBound (normFour K) hc).trans_lt (by rwa [h1]))).trans h1

end TransportAudit.Dyadic
