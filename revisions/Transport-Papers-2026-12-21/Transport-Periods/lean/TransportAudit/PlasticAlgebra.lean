import TransportAudit.PlasticMinor
import TransportAudit.DyadicObstruction

noncomputable section
namespace TransportAudit.Dyadic

variable {K : Type*} [NormedField K]

/-! Eigenvectors of transposes give the contrast equations. -/

variable {a z p : Fin 4 → K} {M : IntMatrix3} {r s : K}

def trans3 (M : IntMatrix3) : IntMatrix3 := fun i j => M j i

lemma eigenContrast (ha : eigen M r a) (hz : eigen (trans3 M) s z) (hne : s ≠ r)
    (h0 : a 0 = 0) (hs : (∑ i, z i) = 0) : Contrast a z := by
  refine ⟨hs, ?_⟩
  have he : (s-r)*(∑ i : Fin 3, tail3 z i * tail3 a i) = 0 := by
    rw [sub_mul,sub_eq_zero,Finset.mul_sum,Finset.mul_sum]
    simp only [← mul_assoc]
    conv_lhs =>
      arg 2
      ext i
      rw [hz]
    conv_rhs =>
      arg 2
      ext i
      rw [mul_right_comm,ha]
    simp only [Finset.sum_mul,trans3]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  simpa [Fin.sum_univ_three,Fin.sum_univ_four,tail3,h0] using h

lemma scaleSum (hz : (∑ i, z i) = 0) (c : K) : (∑ i, c*z i) = 0 := by
  rw [← Finset.mul_sum,hz,mul_zero]

lemma scaleForm (hz : (∑ i, z i^2 / p i) = 0) (c : K) :
    (∑ i, (c*z i)^2 / p i) = 0 := by
  simp only [mul_pow,mul_div_assoc,← Finset.mul_sum,hz,mul_zero]

lemma scaleNodes (hg : ZeroCumulants p a) (c : K) :
    ZeroCumulants p (fun i => c*a i) := by
  have hm (n : ℕ) : raw p (fun i => c*a i) n = c^n*raw p a n := by
    simp only [raw, mul_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold ZeroCumulants
  rw [hm,hm,hm,hm]
  obtain ⟨h0,h3,h4⟩ := hg
  refine ⟨h0,?_,?_⟩
  · linear_combination c^3*h3
  · linear_combination c^4*h4

theorem normalizedObstruction [IsUltrametricDist K] [CharZero K]
    (ht : ‖(2:K)‖ < 1) (roots : ∀ t : K, ∃ c : K, c^2 = t)
    {w : Fin 4 → K} {t : K} (hr : r^3=r+1) (hs : s^3=s+1) (ht' : t^3=t+1)
    (hsr : s ≠ r) (htr : t ≠ r) (hts : t ≠ s)
    (ea : eigen M r a) (ez : eigen (trans3 M) s z) (ew : eigen (trans3 M) t w)
    (na : ∃ i, tail3 a i ≠ 0) (nz : ∃ i, tail3 z i ≠ 0) (nw : ∃ i, tail3 w i ≠ 0)
    (h0 : a 0 = 0) (sz : (∑ i, z i)=0) (sw : (∑ i, w i)=0)
    (hp : ∀ i, p i ≠ 0) (hg : ZeroCumulants p a)
    (fz : ∑ i, z i^2 / p i = 0) (fw : ∑ i, w i^2 / p i = 0) : False := by
  obtain ⟨c,_,n1⟩ := normalizeVector na
  obtain ⟨d,_,n2⟩ := normalizeVector nz
  obtain ⟨b,_,n3⟩ := normalizeVector nw
  have h1 := ea.scale c
  have h2 := ez.scale d
  have h3 := ew.scale b
  have h4 : c*a 0 = 0 := by rw [h0,mul_zero]
  have ha := eigenNodes ht hr h1 n1 h4
  have hz := eigenContrast h1 h2 hsr h4 (scaleSum sz d)
  have hw := eigenContrast h1 h3 htr h4 (scaleSum sw b)
  exact fourAtomObstruction ha ht roots hz hw
    (allBound n2 (zeroUnit ht hs h2 n2 hz.sum))
    (allBound n3 (zeroUnit ht ht' h3 n3 hw.sum))
    (contrastMinor ha ht hs ht' hts h2 h3 n2 n3 hz hw)
    hp (scaleNodes hg c) (scaleForm fz d) (scaleForm fw b)

end TransportAudit.Dyadic
