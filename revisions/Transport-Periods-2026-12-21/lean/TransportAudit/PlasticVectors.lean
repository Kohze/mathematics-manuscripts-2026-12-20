import TransportAudit.PlasticSpan
import TransportAudit.DyadicNodes

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! A multiplication matrix for the unit r becomes an integral
eigenvector problem after extension to a dyadic field. -/

abbrev IntMatrix3 := Fin 3 → Fin 3 → ℤ

def tail3 (x : Fin 4 → K) (j : Fin 3) := x j.succ

def eigen (M : IntMatrix3) (r : K) (x : Fin 4 → K) : Prop :=
  ∀ i : Fin 3, r * tail3 x i = ∑ j : Fin 3, (M i j : K) * tail3 x j

def Normalized (x : Fin 4 → K) : Prop :=
  (∀ i, ‖tail3 x i‖ ≤ 1) ∧ ∃ i, ‖tail3 x i‖ = 1

variable {x : Fin 4 → K} {M : IntMatrix3} {r : K}

omit [IsUltrametricDist K] in
lemma eigen.preserved (he : eigen M r x) : preserved (tail3 x) r :=
  fun i => ⟨M i, he i⟩

def label (i : Fin 4) : Bits := (decide (i = 1), decide (i = 2), decide (i = 3))

omit [IsUltrametricDist K] in
lemma labelValue (h0 : x 0 = 0) (i : Fin 4) : combination (tail3 x) (label i) = x i := by
  fin_cases i <;> norm_num [combination,bit,label,tail3,h0]

lemma eigenNodes (ht : ‖(2:K)‖ < 1) (hr : r^3 = r+1) (he : eigen M r x)
    (hx : Normalized x) (h0 : x 0 = 0) : Nodes x := by
  obtain ⟨hx,i,hi⟩ := hx
  have b (j : Fin 4) : ‖x j‖ ≤ 1 := by
    refine Fin.cases (by simp [h0]) (fun l => hx l) j
  refine ⟨b, ?_, ?_⟩
  · intro j k hj
    have d : diffBits (label j) (label k) ≠ offBits :=
      (show ∀ j k : Fin 4, j ≠ k → diffBits (label j) (label k) ≠ offBits by decide) j k hj
    have hu := (combinationDiff ht hx (label j) (label k)).one
      (allSeven ht hr he.preserved hx hi d)
    rwa [labelValue h0,labelValue h0] at hu
  · have hu := allSeven ht hr he.preserved hx hi
      (show (true,true,true) ≠ offBits by decide)
    simpa [combination,bit,tail3,Fin.sum_univ_four,h0] using hu

omit [IsUltrametricDist K] in
lemma normalizeVector (hn : ∃ j, tail3 x j ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ Normalized (fun i => c*x i) := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖tail3 x i‖)
    Finset.univ_nonempty
  have hu := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
  refine ⟨(tail3 x i)⁻¹, inv_ne_zero (norm_pos_iff.mp hu),?_,i,?_⟩
  · intro k
    change ‖(tail3 x i)⁻¹ * tail3 x k‖ ≤ 1
    rw [norm_mul, norm_inv,inv_mul_le_iff₀ hu,mul_one]
    exact hi k (Finset.mem_univ _)
  · change ‖(tail3 x i)⁻¹ * tail3 x i‖ = 1
    rw [inv_mul_cancel₀ (norm_pos_iff.mp hu),norm_one]

omit [IsUltrametricDist K] in
lemma eigen.scale (he : eigen M r x) (c : K) : eigen M r (fun i => c*x i) := by
  intro i
  have hi := he i
  simp only [tail3] at hi ⊢
  rw [mul_left_comm r c,hi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end TransportAudit.Dyadic
