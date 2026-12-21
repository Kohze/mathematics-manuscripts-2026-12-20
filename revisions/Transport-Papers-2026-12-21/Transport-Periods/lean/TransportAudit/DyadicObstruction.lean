import TransportAudit.DyadicPencil
import TransportAudit.DyadicContrasts

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! A rank-two system of integral rows has a solution near the constant vector. -/

variable {a z w : Fin 4 → K}

lemma correction (hb : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hz0 : ∑ i, z i = 0) (hw0 : ∑ i, w i = 0)
    (hm : ‖minor z w‖ = 1) :
    ∃ d : Fin 4 → K, CloseOne d ∧ d 2 = 1 ∧ d 3 = 1 ∧
          testRow z d = 0 ∧ testRow w d = 0 := by
  let Z := ∑ i, z i ^ 2
  let W := ∑ i, w i ^ 2
  let x := (W*z 1^2-Z*w 1^2)/minor z w
  let y := (Z*w 0^2-W*z 0^2)/minor z w
  have hZ : ‖Z‖ ≤ ‖(2:K)‖ := by
    simpa [hz0,Z] using sumSquares hb
  have hW : ‖W‖ ≤ ‖(2:K)‖ := by
    simpa [hw0,W] using sumSquares hw
  have hx : ‖x‖ ≤ ‖(2:K)‖ := by
    unfold x
    rw [norm_div,hm,div_one]
    exact subBound (mulBound hW (by rw [sq]; exact prodBound (hb _) (hb _)))
      (mulBound hZ (by rw [sq]; exact prodBound (hw _) (hw _)))
  have hy : ‖y‖ ≤ ‖(2:K)‖ := by
    unfold y
    rw [norm_div,hm,div_one]
    exact subBound (mulBound hZ (by rw [sq]; exact prodBound (hw _) (hw _)))
      (mulBound hW (by rw [sq]; exact prodBound (hb _) (hb _)))
  let d : Fin 4 → K := fun i => if i = 0 then x+1 else if i = 1 then y+1 else 1
  have row (v : Fin 4 → K) : testRow v d = (∑ i, v i^2) + x*v 0^2 + y*v 1^2 := by
    norm_num [testRow,d,Fin.sum_univ_four]
    ring
  have hn := normOfUnit hm
  refine ⟨d, ?_, by simp [d], by simp [d], ?_, ?_⟩
  · intro i
    unfold d
    split
    · simpa using hx
    · split
      · simpa using hy
      · simp
  · rw [row]
    change Z + x*z 0^2 + y*z 1^2 = 0
    unfold x y
    field_simp
    unfold minor
    ring
  · rw [row]
    change W + x*w 0^2 + y*w 1^2 = 0
    unfold x y
    field_simp
    unfold minor
    ring

lemma exceptionalDiff (ha : Nodes a) (ht : ‖(2:K)‖ < 1)
    {i j : Fin 4} (hij : i ≠ j) : exceptional a i ≠ exceptional a j := by
  have f (i) : Same (exceptional a i) (a i ^ 2 + offset a) :=
    (exceptionalApprox ha ht i).trans_lt ht
  have b : Same (exceptional a i - exceptional a j) ((a i - a j)^2) := by
    refine ((f i).sub (f j)).trans ?_
    rw [Same,show a i^2+offset a - (a j^2+offset a) - (a i - a j)^2 =
       2*a j*(a i-a j) by ring]
    exact smallMul (smallMul ht (ha.bound j)) (ha.separated i j hij).le
  exact sub_ne_zero.mp (normOfUnit (b.one (by simp [norm_pow,ha.separated i j hij])))
lemma minorSquare (hb : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (ht : ‖(2:K)‖ < 1) (hm : ‖z 0*w 1-z 1*w 0‖ = 1) :
    ‖minor z w‖ = 1 := by
  refine unitPerturb (y := (z 0*w 1-z 1*w 0)^2) (by rw [norm_pow,hm,one_pow]) ?_
  have eq : minor z w - (z 0*w 1-z 1*w 0)^2 = 2*z 1*w 0*(z 0*w 1-z 1*w 0) := by
    unfold minor
    ring
  rw [eq]
  exact smallMul (smallMul (smallMul ht (hb _)) (hw _)) hm.le

variable [CharZero K]

/-- The four-atom obstruction over an ultrametric field.
The two vanishing forms are bilinear, with no complex conjugation inside each sum. -/
theorem fourAtomObstruction (ha : Nodes a) (ht : ‖(2:K)‖ < 1)
    (roots : ∀ t : K, ∃ c : K, c^2 = t)
    (hz : Contrast a z) (hw : Contrast a w) (bz : ∀ i, ‖z i‖ ≤ 1)
    (bw : ∀ i, ‖w i‖ ≤ 1) (hm : ‖z 0*w 1-z 1*w 0‖ = 1)
    {p : Fin 4 → K} (hp : ∀ i, p i ≠ 0) (hg : ZeroCumulants p a)
    (fz : ∑ i, z i^2 / p i = 0) (fw : ∑ i, w i^2 / p i = 0) : False := by
  have hm' := minorSquare bz bw ht hm
  obtain ⟨d,hd,d2,d3,zd,wd⟩ := correction bz bw hz.sum hw.sum hm'
  simp only [div_eq_mul_inv] at fz fw
  obtain ⟨A,B,e⟩ := spanLine (r := fun i => (p i)⁻¹) (normOfUnit hm') fz fw zd wd
    (exceptionalRelation hz) (exceptionalRelation hw) d2 d3
    (exceptionalDiff ha ht (by decide))
  exact noReciprocalLine ha ht roots hd e (fun i => inv_ne_zero (hp i)) (by simpa using hg)

end TransportAudit.Dyadic
