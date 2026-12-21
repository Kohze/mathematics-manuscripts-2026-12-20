import TransportAudit.PlasticVectors
import TransportAudit.DyadicContrasts

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The two nonreal dual rows remain independent after dyadic reduction. -/

variable {a z w : Fin 4 → K} {M : IntMatrix3} {s t : K}

omit [IsUltrametricDist K] in
lemma Contrast.bracket (hz : Contrast a z) (hw : Contrast a w) :
    Contrast a (fun i => z 0*w i - w 0*z i) := by
  constructor
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hz.sum,hw.sum]
    ring
  · simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hz.dot,hw.dot]
    ring

lemma smallContrast (h : Nodes a) (hz : Contrast a z)
    (h0 : z 0 = 0) (h1 : ‖z 1‖ < 1) : ∀ i, ‖z i‖ < 1 := by
  obtain ⟨hs,hd⟩ := hz
  simp only [Fin.sum_univ_four,h0,zero_mul,zero_add] at hs hd
  have h2 : ‖z 2‖ < 1 := by
    have e : z 2*(a 2-a 3) = -z 1*(a 1-a 3) := by
      linear_combination hd - a 3*hs
    have hu := congrArg (fun x : K => ‖x‖) e
    rw [norm_mul, norm_mul, norm_neg, h.separated 2 3 (by decide),
      h.separated 1 3 (by decide),mul_one,mul_one] at hu
    exact hu.trans_lt h1
  have h3 : ‖z 3‖ < 1 := by
    rw [show z 3 = -(z 1+z 2) by linear_combination hs, norm_neg]
    exact addStrict h1 h2
  intro i
  fin_cases i
  · simp [h0]
  · exact h1
  · exact h2
  · exact h3

lemma zeroUnit (ht : ‖(2:K)‖ < 1) (hs : s^3=s+1)
    (he : eigen M s z) (hn : Normalized z) (h0 : ∑ i, z i = 0) :
    ‖z 0‖ = 1 := by
  obtain ⟨h,i,hi⟩ := hn
  have su := allSeven ht hs he.preserved h hi (show (true,true,true) ≠ offBits by decide)
  have e : ‖z 1+z 2+z 3‖ = 1 := by
    simpa [combination,bit,tail3] using su
  rw [Fin.sum_univ_four] at h0
  rw [show z 0 = -(z 1+z 2+z 3) by linear_combination h0,norm_neg]
  exact e

omit [IsUltrametricDist K] in
lemma allBound (hn : Normalized z) (h0 : ‖z 0‖ = 1) (i : Fin 4) :
    ‖z i‖ ≤ 1 := by
  exact Fin.cases h0.le (fun j => hn.1 j) i

lemma contrastMinor (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (hs : s^3=s+1) (ht' : t^3=t+1) (hst : t ≠ s)
    (ez : eigen M s z) (ew : eigen M t w) (nz : Normalized z) (nw : Normalized w)
    (hz : Contrast a z) (hw : Contrast a w) :
    ‖z 0*w 1-z 1*w 0‖ = 1 := by
  have z0 := zeroUnit ht hs ez nz hz.sum
  have w0 := zeroUnit ht ht' ew nw hw.sum
  have bz := allBound nz z0
  have bw := allBound nw w0
  refine le_antisymm (subBound (prodBound (bz 0) (bw 1)) (prodBound (bz 1) (bw 0)))
    (le_of_not_gt ?_)
  intro hh
  have sm := smallContrast h (hz.bracket hw) (by ring)
    (by simpa only [mul_comm (w 0)] using hh)
  obtain ⟨i,hi⟩ := nw.2
  have bound (j : Fin 3) : ‖(M i j : K) *
       (z 0*tail3 w j - w 0*tail3 z j)‖ < 1 := by
    rw [mul_comm]
    exact smallMul (sm j.succ) (norm_intCast_le_one _ _)
  have he : (t-s)*z 0*tail3 w i =
      (∑ j, (M i j : K)*(z 0*tail3 w j - w 0*tail3 z j))
        - (z 0*tail3 w i-w 0*tail3 z i)*s := by
    simp only [Fin.sum_univ_three]
    have h1 := ez i
    have h2 := ew i
    simp only [Fin.sum_univ_three] at h1 h2
    linear_combination z 0*h2 - w 0*h1
  have he' : ‖(t-s)*z 0*tail3 w i‖ < 1 := by
    rw [he,Fin.sum_univ_three]
    exact subStrict (addStrict (addStrict (bound 0) (bound 1)) (bound 2))
      (smallMul (sm i.succ) (plasticUnit hs).le)
  rw [norm_mul,norm_mul,hi,z0,plasticSep ht ht' hs hst,mul_one,mul_one] at he'
  exact he'.false

end TransportAudit.Dyadic
