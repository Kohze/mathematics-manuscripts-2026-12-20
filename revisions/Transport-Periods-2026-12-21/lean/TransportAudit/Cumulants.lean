import TransportAudit.DyadicCore

noncomputable section
namespace TransportAudit.Dyadic

variable {K : Type*} [Field K]

/-! Homogeneous moment equations for four weights. -/

def raw (p a : Fin 4 → K) (j : ℕ) : K := ∑ i, p i * (a i)^j

structure GaussianEq (x y z w u : K) : Prop where
  total : x ≠ 0
  cubic : x^2*w - 3*x*y*z + 2*y^3 = 0
  quartic : x^3*u - 3*x^2*z^2 + 2*y^4 = 0

def ZeroCumulants (p a : Fin 4 → K) : Prop :=
  GaussianEq (∑ i, p i) (raw p a 1) (raw p a 2) (raw p a 3) (raw p a 4)

lemma fromCentered {p a : Fin 4 → K} (mass : ∑ i, p i = 1)
    (skew : ∑ i, p i * (a i - raw p a 1)^3 = 0)
    (four : ∑ i, p i * (a i - raw p a 1)^4 =
            3*(∑ i, p i * (a i - raw p a 1)^2)^2) :
    ZeroCumulants p a := by
  let m := raw p a 1
  have shift (j : ℕ) : raw p (fun i => a i - m) j =
      ∑ i, p i * (a i - m)^j := rfl
  have aux2 : raw p (fun i => a i - m) 2 =
      raw p a 2 - 2*m*raw p a 1 + m^2*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  have aux3 : raw p (fun i => a i - m) 3 =
      raw p a 3 - 3*m*raw p a 2 + 3*m^2*raw p a 1 - m^3*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  have aux4 : raw p (fun i => a i - m) 4 =
      raw p a 4 - 4*m*raw p a 3 + 6*m^2*raw p a 2 - 4*m^3*raw p a 1 +
      m^4*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  rw [shift, mass] at aux2 aux3 aux4
  change ∑ i, p i * (a i - m)^3 = 0 at skew
  change ∑ i, p i * (a i - m)^4 = 3*(∑ i, p i * (a i - m)^2)^2 at four
  rw [aux3] at skew
  rw [aux2, aux4] at four
  unfold ZeroCumulants
  rw [mass]
  dsimp only [m] at skew four
  refine ⟨one_ne_zero, ?_, ?_⟩
  · linear_combination skew
  · linear_combination four + 4*(raw p a 1)*skew

lemma rescale {p a : Fin 4 → K} (h : ZeroCumulants p a) {d : K} (hd : d ≠ 0) :
    ZeroCumulants (fun i => d*p i) a := by
  have r (j : ℕ) : raw (fun i => d*p i) a j = d * raw p a j := by
    simp only [raw, Finset.mul_sum, mul_assoc]
  unfold ZeroCumulants
  rw [r, r, r, r, ← Finset.mul_sum]
  obtain ⟨h0,h3,h4⟩ := h
  refine ⟨mul_ne_zero hd h0, ?_, ?_⟩
  · linear_combination d^3*h3
  · linear_combination d^4*h4

lemma translate {p a : Fin 4 → K} (h : ZeroCumulants p a) (c : K) :
    ZeroCumulants p (fun i => a i + c) := by
  have r1 : raw p (fun i => a i + c) 1 = raw p a 1 + c*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  have r2 : raw p (fun i => a i + c) 2 = raw p a 2 +
      2*c*raw p a 1 + c^2*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  have r3 : raw p (fun i => a i + c) 3 = raw p a 3 +
      3*c*raw p a 2 + 3*c^2*raw p a 1 + c^3*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  have r4 : raw p (fun i => a i + c) 4 = raw p a 4 +
      4*c*raw p a 3 + 6*c^2*raw p a 2 + 4*c^3*raw p a 1 + c^4*(∑ i, p i) := by
    simp only [raw, Fin.sum_univ_four]; ring
  unfold ZeroCumulants
  rw [r1,r2,r3,r4]
  obtain ⟨h0,h3,h4⟩ := h
  refine ⟨h0, ?_, ?_⟩
  · linear_combination h3
  · linear_combination h4 + 4*c*(∑ i, p i)*h3

end TransportAudit.Dyadic
