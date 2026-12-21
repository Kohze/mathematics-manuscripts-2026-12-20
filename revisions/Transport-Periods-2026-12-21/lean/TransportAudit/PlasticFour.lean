import TransportAudit.PlasticAlgebra
import TransportAudit.DyadicEmbedding

noncomputable section
namespace TransportAudit.Dyadic

/-! The local contradiction over C₂ yields an obstruction over the ordinary
complex numbers and for real probability weights. -/

variable {K E : Type*} [NormedField K] [NormedField E]

lemma mapCubic (f : K →+* E) {r : K} (hr : r^3 = r+1) : f r ^ 3 = f r + 1 := by
  simpa only [map_pow,map_add,map_one] using congrArg f hr

lemma mapEigen (f : K →+* E) {M : IntMatrix3} {r : K} {a : Fin 4 → K}
    (h : eigen M r a) : eigen M (f r) (fun i => f (a i)) := by
  intro i
  simpa only [tail3,map_sum,map_mul,map_intCast] using congrArg f (h i)

lemma mapTail (f : K →+* E) {a : Fin 4 → K} (h : ∃ i, tail3 a i ≠ 0) :
    ∃ i, tail3 (fun j => f (a j)) i ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, (map_ne_zero_iff f f.injective).mpr hi⟩

lemma mapZeroSum (f : K →+* E) {a : Fin 4 → K} (h : (∑ i, a i) = 0) :
    (∑ i, f (a i)) = 0 := by
  simpa only [map_sum,map_zero] using congrArg f h

lemma mapForm (f : K →+* E) {a p : Fin 4 → K} (h : (∑ i, a i^2 / p i) = 0) :
    (∑ i, f (a i)^2 / f (p i)) = 0 := by
  simpa only [map_sum,map_zero,map_pow,map_div₀] using congrArg f h

lemma mapCumulants (f : K →+* E) {p a : Fin 4 → K} (h : ZeroCumulants p a) :
    ZeroCumulants (fun i => f (p i)) (fun i => f (a i)) := by
  obtain ⟨hm,h3,h4⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [← map_sum]; exact (map_ne_zero_iff f f.injective).mpr hm
  · simpa only [raw,map_sub,map_sum,map_mul,map_pow,map_ofNat,map_add,map_zero]
      using congrArg f h3
  · simpa only [raw,map_sub,map_sum,map_mul,map_pow,map_ofNat,map_add,map_zero]
      using congrArg f h4

theorem plasticComplex {a p z w : Fin 4 → ℂ} {M : IntMatrix3} {r s t : ℂ}
    (hr : r^3=r+1) (hs : s^3=s+1) (ht : t^3=t+1)
    (hsr : s ≠ r) (htr : t ≠ r) (hts : t ≠ s)
    (ea : eigen M r a) (ez : eigen (trans3 M) s z) (ew : eigen (trans3 M) t w)
    (na : ∃ i, tail3 a i ≠ 0) (nz : ∃ i, tail3 z i ≠ 0) (nw : ∃ i, tail3 w i ≠ 0)
    (h0 : a 0 = 0) (sz : (∑ i, z i)=0) (sw : (∑ i, w i)=0)
    (hp : ∀ i, p i ≠ 0) (hg : ZeroCumulants p a)
    (fz : ∑ i, z i^2 / p i = 0) (fw : ∑ i, w i^2 / p i = 0) : False := by
  obtain ⟨f⟩ := complexEmbedding
  exact normalizedObstruction padicTwoSmall padicRoots (mapCubic f hr)
    (mapCubic f hs) (mapCubic f ht) (f.injective.ne hsr) (f.injective.ne htr)
    (f.injective.ne hts) (mapEigen f ea) (mapEigen f ez) (mapEigen f ew)
    (mapTail f na) (mapTail f nz) (mapTail f nw) (by simp [h0])
    (mapZeroSum f sz) (mapZeroSum f sw) (fun i => (map_ne_zero_iff f f.injective).mpr (hp i))
    (mapCumulants f hg) (mapForm f fz) (mapForm f fw)
open scoped ComplexConjugate

/-- The arithmetic obstruction in the ordinary Gaussian problem. The
matrix acts on the column of the three support differences. Its
transpose acts on the complex dual column. No algebraicity of the
probabilities is needed. -/
theorem plasticFour {a p : Fin 4 → ℝ} {M : IntMatrix3} {r : ℝ} {s : ℂ}
    {z : Fin 4 → ℂ}
    (hr : r^3=r+1) (hs : s^3=s+1) (hsi : s.im ≠ 0)
    (ea : eigen M r a) (ez : eigen (trans3 M) s z)
    (na : ∃ i, tail3 a i ≠ 0) (nz : ∃ i, tail3 z i ≠ 0)
    (h0 : a 0 = 0) (sz : (∑ i, z i)=0)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)
    (skew : ∑ i, p i * (a i - raw p a 1)^3 = 0)
    (four : ∑ i, p i * (a i - raw p a 1)^4 =
            3*(∑ i, p i * (a i - raw p a 1)^2)^2) :
    (∑ i, z i^2 / (p i : ℂ)) ≠ 0 := by
  intro fz
  let f := Complex.ofRealHom
  let g : ℂ →+* ℂ := (starRingEnd ℂ)
  have hsr : s ≠ f r := fun e => hsi (by rw [e]; rfl)
  have htr : g s ≠ f r := by
    intro he
    have e := congrArg Complex.im he
    simp [g,f] at e
    exact hsi e
  have hts : g s ≠ s := by
    intro he
    have e := congrArg Complex.im he
    simp [g] at e
    exact hsi (by linarith)
  have fc : ∑ i, g (z i)^2 / f (p i) = 0 := by
    simpa [f,g] using (mapForm g (p:=fun i => (p i:ℂ)) fz)
  exact plasticComplex (mapCubic f hr) hs (mapCubic g hs) hsr htr hts
    (mapEigen f ea) ez (mapEigen g ez) (mapTail f na) nz (mapTail g nz)
    (by simp [h0]) sz (mapZeroSum g sz)
    (fun i => (map_ne_zero_iff f f.injective).mpr (hp i).ne')
    (mapCumulants f (fromCentered mass skew four)) fz fc

end TransportAudit.Dyadic
