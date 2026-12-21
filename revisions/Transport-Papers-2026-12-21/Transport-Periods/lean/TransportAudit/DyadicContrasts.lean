import TransportAudit.DyadicNodes

noncomputable section
namespace TransportAudit.Dyadic

variable {K : Type*} [NormedField K]

/-! Two independent isotropic contrast rows define precisely the reciprocal line. -/

variable {a z w r : Fin 4 → K}

structure Contrast (a z : Fin 4 → K) : Prop where
  sum : (∑ i, z i) = 0
  dot : (∑ i, z i * a i) = 0

def testRow (z r : Fin 4 → K) : K := ∑ i, z i ^ 2 * r i

def minor (z w : Fin 4 → K) : K := z 0^2*w 1^2-z 1^2*w 0^2

set_option maxHeartbeats 600000 in
lemma slopeRelation (h : Contrast a z) : testRow z (slope a) = 0 := by
  have he : testRow z (slope a) =
      (∑ i, z i)*(∑ i, z i*slope a i)
      - 2*((∑ i, z i)*raw z a 3 - (∑ i, z i*a i)*raw z a 2)
      + (∑ i, a i)*((∑ i, z i)*raw z a 2 - (∑ i, z i*a i)^2) := by
    norm_num [raw,testRow,Fin.sum_univ_four,slope,Fin.prod_univ_four]
    ring
  simp [he,h.sum,h.dot]

lemma exceptionalRelation (h : Contrast a z) : testRow z (exceptional a) = 0 := by
  have he : testRow z (exceptional a) = testRow z (slope a) * (factor a)⁻¹ := by
    simp only [testRow,exceptional,div_eq_mul_inv,Finset.sum_mul,mul_assoc]
  rw [he,slopeRelation h,zero_mul]

lemma rowUnique {s : Fin 4 → K} (hm : minor z w ≠ 0)
    (hz : testRow z r = testRow z s) (hw : testRow w r = testRow w s)
    (h2 : r 2 = s 2) (h3 : r 3 = s 3) : r = s := by
  simp only [testRow,Fin.sum_univ_four,h2,h3] at hz hw
  have h0 : minor z w * (r 0 - s 0) = 0 := by
    unfold minor
    linear_combination w 1^2 * hz - z 1^2 * hw
  have h1 : minor z w * (r 1 - s 1) = 0 := by
    unfold minor
    linear_combination z 0^2 * hw - w 0^2 * hz
  have e0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hm)
  have e1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hm)
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact h2
  · exact h3

lemma rowCombine {f g : Fin 4 → K} (u v : K)
    (hf : testRow z f = 0) (hg : testRow z g = 0) :
    testRow z (fun i => u*f i + v*g i) = 0 := by
  have he : testRow z (fun i => u*f i + v*g i) = u*(testRow z f)+v*(testRow z g) := by
    simp only [testRow, Fin.sum_univ_four]
    ring
  rw [he,hf,hg,mul_zero,mul_zero,add_zero]

lemma spanLine {d R : Fin 4 → K} (hm : minor z w ≠ 0)
    (hz : testRow z r = 0) (hw : testRow w r = 0)
    (zd : testRow z d = 0) (wd : testRow w d = 0)
    (zR : testRow z R = 0) (wR : testRow w R = 0)
    (d2 : d 2 = 1) (d3 : d 3 = 1) (hR : R 2 ≠ R 3) :
    ∃ A B : K, ∀ i, r i = A*d i + B*R i := by
  let B := (r 2 - r 3)/(R 2 - R 3)
  let A := r 2 - B * R 2
  have he : B * (R 2-R 3) = r 2-r 3 := div_mul_cancel₀ _ (sub_ne_zero.mpr hR)
  have eq : r = fun i => A*d i + B*R i := by
    apply rowUnique hm (hz.trans (rowCombine A B zd zR).symm)
      (hw.trans (rowCombine A B wd wR).symm)
    · rw [d2, mul_one]
      exact (sub_add_cancel _ _).symm
    · rw [d3,mul_one]
      unfold A
      linear_combination he
  exact ⟨A,B,fun i => congrFun eq i⟩

end TransportAudit.Dyadic
