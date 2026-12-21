import TransportAudit.DyadicReduction

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The seven nonzero binary combinations of 1, r, r² for r³ = r + 1. -/

abbrev Bits := Bool × Bool × Bool

def bit (x : K) (i : Bool) := if i then x else 0

def combination (x : Fin 3 → K) (i : Bits) :=
  bit (x 0) i.1 + bit (x 1) i.2.1 + bit (x 2) i.2.2

def diffBits (i j : Bits) : Bits :=
  (xor i.1 j.1, xor i.2.1 j.2.1, xor i.2.2 j.2.2)

def offBits : Bits := (false,false,false)

def powers (r : K) (i : Fin 3) : K := r ^ i.val

lemma plasticUnit {r : K} (h : r^3 = r+1) : ‖r‖ = 1 := by
  rcases lt_trichotomy ‖r‖ 1 with hlt|heq|hgt
  · have hl : ‖r^3‖ < 1 := by
      rw [norm_pow]
      simpa using pow_lt_pow_left₀ hlt (norm_nonneg _) (show (3:ℕ) ≠ 0 by decide)
    rw [h,add_comm,largePlus (by simpa using hlt), norm_one] at hl
    exact hl.false.elim
  · exact heq
  · have he := congrArg (fun x : K => ‖x‖) h
    rw [norm_pow,largePlus (by simpa using hgt)] at he
    nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < ‖r‖^2 + ‖r‖ by positivity)]

lemma plasticMinusOne {r : K} (h : r^3 = r+1) : ‖r-1‖ = 1 := by
  have he : (r-1)*(r*(r+1)) = 1 := by linear_combination h
  have e := congrArg (fun x : K => ‖x‖) he
  rw [norm_mul, norm_mul, ← h, norm_pow, plasticUnit h, one_pow, mul_one, mul_one, norm_one] at e
  exact e

lemma plasticSep {r s : K} (ht : ‖(2:K)‖ < 1) (hr : r^3 = r+1)
    (hs : s^3 = s+1) (hn : r ≠ s) : ‖r-s‖ = 1 := by
  have mr := plasticUnit hr
  have ms := plasticUnit hs
  have he : r^2 + r*s + s^2 - 1 = 0 := by
    apply (mul_eq_zero.mp (show (r-s)*(r^2+r*s+s^2-1)=0 by
      linear_combination hr-hs)).resolve_left (sub_ne_zero.mpr hn)
  have he1 : ‖r^2-1‖ = 1 := by
    rw [show r^2-1=(r-1)*(r+1) by ring,norm_mul,← hr,norm_pow,plasticMinusOne hr,
      mr,one_pow,mul_one]
  refine le_antisymm (subBound mr.le ms.le) (le_of_not_gt ?_)
  intro hlt
  have bad : ‖r^2-1‖ < 1 := by
    rw [show r^2-1 = (r-s)*(2*r+s)-2*r*r by linear_combination he]
    exact subStrict (smallMul hlt (addBound (mulBound ht.le mr.le) ms.le))
      (smallMul (smallMul ht mr.le) mr.le)
  exact bad.ne he1

omit [IsUltrametricDist K] in
lemma bitDiff {x : K} (ht : ‖(2:K)‖ < 1) (h : ‖x‖ ≤ 1) (i j : Bool) :
    Same (bit x i - bit x j) (bit x (xor i j)) := by
  have he : ‖-x-x‖ < 1 := by
    rw [show -x-x=-(2*x) by ring,norm_neg]
    exact smallMul ht h
  cases i <;> cases j <;> simp [Same,bit,he]

lemma combinationDiff {x : Fin 3 → K} (ht : ‖(2:K)‖ < 1) (h : ∀ i, ‖x i‖ ≤ 1)
    (i j : Bits) :
    Same (combination x i - combination x j) (combination x (diffBits i j)) := by
  have hk := ((bitDiff ht (h 0) i.1 j.1).add
      (bitDiff ht (h 1) i.2.1 j.2.1)).add (bitDiff ht (h 2) i.2.2 j.2.2)
  unfold Same combination diffBits at *
  dsimp only
  convert hk using 3
  ring

lemma powersUnit {r : K} (ht : ‖(2:K)‖ < 1) (hr : r^3 = r+1)
    {i : Bits} (hi : i ≠ offBits) : ‖combination (powers r) i‖ = 1 := by
  have mr := plasticUnit hr
  have h4 : r^4 = r+r^2 := by linear_combination r*hr
  have h5 : r^5 = 1+r+r^2 := by linear_combination (r^2+1)*hr
  have h6 : ‖1+r^2‖ = 1 := by
    refine unitPerturb (y:=r^6) (by simp [norm_pow,mr]) ?_
    rw [show 1+r^2-r^6=-(2*r) by linear_combination -(r^3+r+1)*hr, norm_neg]
    exact smallMul ht mr.le
  rcases i with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [offBits] at hi <;> norm_num [combination,bit,powers]
  all_goals first
    | exact mr
    | exact Or.inl mr
    | exact h6
    | rw [add_comm,← hr,norm_pow,mr,one_pow]
    | rw [← h4,norm_pow,mr,one_pow]
    | rw [← h5,norm_pow,mr,one_pow]

end TransportAudit.Dyadic
