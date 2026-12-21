import TransportAudit.PlasticBits

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The integer span of a normalized eigenvector contains a full set
of eight distinct residues. This avoids making any choice of prime ideals. -/

variable {x : Fin 3 → K} {r : K}

def represented (x : Fin 3 → K) (z : K) : Prop :=
  ∃ v : Fin 3 → ℤ, z = ∑ i, (v i : K)*x i

def preserved (x : Fin 3 → K) (r : K) : Prop :=
  ∀ i, represented x (r*x i)

omit [IsUltrametricDist K] in
lemma represented.self (x : Fin 3 → K) (i : Fin 3) : represented x (x i) := by
  refine ⟨fun j => if i=j then 1 else 0,?_⟩
  simp

omit [IsUltrametricDist K] in
lemma represented.add {u v : K} (hu : represented x u) (hv : represented x v) :
    represented x (u+v) := by
  obtain ⟨s,rfl⟩ := hu
  obtain ⟨t,rfl⟩ := hv
  refine ⟨fun i => s i+t i,?_⟩
  simp [add_mul,Finset.sum_add_distrib]

omit [IsUltrametricDist K] in
lemma represented.times {u : K} (h : preserved x r) (hu : represented x u) :
    represented x (r*u) := by
  obtain ⟨s,rfl⟩ := hu
  unfold preserved represented at h
  choose v hv using h
  refine ⟨fun j => ∑ i, s i*v i j,?_⟩
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,hv,Finset.mul_sum]
  simp only [mul_assoc]

omit [IsUltrametricDist K] in
lemma represented.bitmul {u c : K} (hu : represented x (c*u)) (b : Bool) :
    represented x (c*bit u b) := by
  cases b
  · exact ⟨fun _ => 0,by simp [bit]⟩
  · exact hu

omit [IsUltrametricDist K] in
lemma represented.monomialSum (h : preserved x r) (i : Fin 3) (b : Bits) :
    represented x (x i * combination (powers r) b) := by
  rw [combination,mul_add,mul_add]
  apply represented.add
  · apply represented.add
    · apply represented.bitmul
      simpa [powers] using represented.self x i
    · apply represented.bitmul
      simpa [powers,mul_comm] using h i
  · apply represented.bitmul
    simpa [powers,sq,mul_comm,mul_left_comm,mul_assoc] using represented.times h (h i)

lemma integerBit (ht : ‖(2:K)‖ < 1) (u : K) (hu : ‖u‖ ≤ 1) (n : ℤ) :
    ∃ b : Bool, Same ((n:K)*u) (bit u b) := by
  obtain ⟨m,hm|hm⟩ := n.even_or_odd'
  · refine ⟨false,?_⟩
    rw [hm,Int.cast_mul,Int.cast_ofNat]
    exact Same.zero (smallMul (smallMul ht (norm_intCast_le_one _ m)) hu)
  · refine ⟨true,?_⟩
    rw [hm,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,add_mul,one_mul]
    simpa [Same,bit] using smallMul (smallMul ht (norm_intCast_le_one _ m)) hu

lemma reduceBits (ht : ‖(2:K)‖ < 1) (hx : ∀ i, ‖x i‖ ≤ 1)
    {u : K} (hu : represented x u) :
    ∃ b : Bits, Same u (combination x b) := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨i,hi⟩ := integerBit ht _ (hx 0) (v 0)
  obtain ⟨j,hj⟩ := integerBit ht _ (hx 1) (v 1)
  obtain ⟨k,hk⟩ := integerBit ht _ (hx 2) (v 2)
  exact ⟨(i,j,k), by rw [Fin.sum_univ_three]; exact (hi.add hj).add hk⟩
lemma powersApart (ht : ‖(2:K)‖ < 1) (hr : r^3 = r+1) {i j : Bits} (h : i ≠ j) :
    ‖combination (powers r) i - combination (powers r) j‖ = 1 := by
  have hb (l : Fin 3) : ‖powers r l‖ ≤ 1 := by simp [powers,norm_pow,plasticUnit hr]
  have hd : diffBits i j ≠ offBits := by
    exact (show ∀ x y : Bits, x ≠ y → diffBits x y ≠ offBits by decide) i j h
  exact (combinationDiff ht hb i j).one (powersUnit ht hr hd)

lemma allSeven (ht : ‖(2:K)‖ < 1) (hr : r^3 = r+1) (h : preserved x r)
    (hx : ∀ i, ‖x i‖ ≤ 1) {i : Fin 3} (hi : ‖x i‖ = 1)
    {b : Bits} (hb : b ≠ offBits) : ‖combination x b‖ = 1 := by
  choose f hf using fun t => reduceBits ht hx (represented.monomialSum h i t)
  have he : Function.Injective f := by
    intro j k eq
    by_contra hn
    have hu := hf j
    rw [eq] at hu
    have hp := hu.trans (hf k).symm
    rw [Same,← mul_sub,norm_mul,hi,one_mul,powersApart ht hr hn] at hp
    exact hp.false
  have hz : f offBits = offBits := by
    -- The choice function need not a priori respect zero. Use
    -- the inverse image of the zero bit vector instead.
    obtain ⟨j,hj⟩ := Finite.surjective_of_injective he offBits
    have hh := hf j
    rw [hj,show combination x offBits = 0 by simp [combination,offBits,bit],Same,
        sub_zero,norm_mul,hi,one_mul] at hh
    by_cases h0 : j = offBits
    · rwa [h0] at hj
    · rw [powersUnit ht hr h0] at hh
      exact hh.false.elim
  obtain ⟨t,rfl⟩ := Finite.surjective_of_injective he b
  have h0 : t ≠ offBits := fun e => hb ((congrArg f e).trans hz)
  exact (hf t).symm.one (by rw [norm_mul,hi,powersUnit ht hr h0,mul_one])

end TransportAudit.Dyadic
