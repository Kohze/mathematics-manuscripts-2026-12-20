import TransportAudit.DyadicPole
import TransportAudit.DyadicLocal

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The two projective charts of the line of reciprocal weights. -/

variable {a d r : Fin 4 → K} {A B : K}

omit [IsUltrametricDist K] in
lemma divWeights (hg : ZeroCumulants (fun i => (r i)⁻¹) a) (hB : B ≠ 0) :
    ZeroCumulants (fun i => (r i / B)⁻¹) a := by
  simp only [inv_div]
  simpa only [div_eq_mul_inv] using rescale hg hB

lemma firstChart (h : Nodes a) (ht : ‖(2:K)‖ < 1) (hd : CloseOne d)
    (he : ∀ i, r i = A*d i + B*exceptional a i) (hB : ‖B‖ < ‖A‖)
    (hg : ZeroCumulants (fun i => (r i)⁻¹) a) : False := by
  have hn := norm_pos_iff.mp ((norm_nonneg _).trans_lt hB)
  refine constWeights h ht ?_ (divWeights hg hn)
  intro i
  have eq : r i / A - 1 = d i - 1 + B/A*exceptional a i := by
    rw [he i]
    field_simp
    ring
  rw [Same,eq]
  apply addStrict ((hd i).trans_lt ht)
  rw [norm_mul, exceptionalUnit h ht, mul_one, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hn)).mpr hB

variable [CharZero K]

lemma secondChart (h : Nodes a) (ht : ‖(2:K)‖ < 1) (hd : CloseOne d)
    (he : ∀ i, r i = A*d i + exceptional a i) (hA : ‖A‖ ≤ 1) (hr : ∀ i, r i ≠ 0)
    {c : K} (hc : c^2 = offset a + A)
    (hg : ZeroCumulants (fun i => (r i)⁻¹) a) : False := by
  by_cases hu : ∀ i, ‖r i‖ = 1
  · exact noUnitPencil h ht hd hu he hA hc hg
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  have hl : ‖r i‖ < 1 := by
    refine lt_of_le_of_ne ?_ hi
    rw [he]
    exact addBound (prodBound hA (hd.unit ht i).le) (exceptionalUnit h ht i).le
  refine noPole h ht (hr i) hl (c := c) ?_ hg
  intro j
  rw [he]
  exact (squareApprox h ht hd hA hc j).trans_lt ht

theorem noReciprocalLine (h : Nodes a) (ht : ‖(2:K)‖ < 1)
    (roots : ∀ t : K, ∃ c : K, c^2 = t) (hd : CloseOne d)
    (he : ∀ i, r i = A*d i + B*exceptional a i) (hr : ∀ i, r i ≠ 0)
    (hg : ZeroCumulants (fun i => (r i)⁻¹) a) : False := by
  rcases lt_or_ge ‖B‖ ‖A‖ with hB|hB
  · exact firstChart h ht hd he hB hg
  have hn : B ≠ 0 := by
    intro hz
    rw [hz,norm_zero, norm_le_zero_iff] at hB
    apply hr 0
    rw [he 0,hB,hz,zero_mul,zero_mul,add_zero]
  obtain ⟨c,hc⟩ := roots (offset a + A/B)
  have he' (i) : r i / B = A/B*d i + exceptional a i := by
    rw [he i]
    field_simp
  exact secondChart h ht hd he' (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hn)).mpr hB)
    (fun i => div_ne_zero (hr i) hn) hc (divWeights hg hn)

end TransportAudit.Dyadic
