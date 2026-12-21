import TransportAudit.DyadicUnit

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! One reciprocal has positive valuation. Translate that position to zero. -/

variable {a r : Fin 4 → K}

lemma largeTotal {i : Fin 4} (hi : r i ≠ 0) (h : ‖r i‖ < 1)
    (hu : ∀ j, j ≠ i → ‖r j‖ = 1) :
    1 < ‖∑ j, (r j)⁻¹‖ := by
  have hx : 1 < ‖(r i)⁻¹‖ := by
    rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hi)]
    exact h
  have sm : ‖∑ j ∈ Finset.univ.erase i, (r j)⁻¹‖ ≤ 1 := by
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j hj
    rw [norm_inv, hu j (Finset.mem_erase.mp hj).1, inv_one]
  rw [← Finset.add_sum_erase Finset.univ (fun j => (r j)⁻¹) (Finset.mem_univ i),
    largePlus (sm.trans_lt hx)]
  exact hx

lemma poleRaw (ha : Nodes a) {i : Fin 4} (hz : a i = 0)
    (hu : ∀ j, j ≠ i → ‖r j‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    ‖raw (fun j => (r j)⁻¹) a n‖ ≤ 1 := by
  apply sumBound
  intro j
  by_cases h : j = i
  · simp [h,hz,zero_pow hn]
  exact prodBound (by simp [hu j h]) (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha.bound j))

lemma poleThird (ha : Nodes a) {i : Fin 4} (hz : a i = 0)
    (hu : ∀ j, j ≠ i → ‖r j‖ = 1) (hs : ∀ j, Same (r j) (a j^2)) :
    ‖raw (fun j => (r j)⁻¹) a 3‖ = 1 := by
  refine (Same.sum ?_).one ha.total
  intro j
  by_cases h : j = i
  · simp [h,hz,Same.refl]
  have h2 : Same ((r j)⁻¹ * a j^2) 1 := by
    rw [Same,unitRatio (hu j h)]
    exact hs j
  have h3 := h2.mul (Same.refl (a j)) (by simp) (ha.bound j)
  rwa [one_mul,mul_assoc,← pow_succ] at h3

lemma poleBalance {x y z w u : K} (h : GaussianEq x y z w u) (ht : ‖(2:K)‖ < 1)
    (hx : 1 < ‖x‖) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) : False := by
  have hl : ‖x‖ < ‖x‖^2 := by nlinarith
  have sm : ‖3*x*y*z - 2*y^3‖ < ‖x‖^2 := by
    apply subStrict
    · refine (mulBound (mulBound ?_ hy) hz).trans_lt hl
      rw [norm_mul, normThree ht, one_mul]
    · refine (mulBound le_rfl ?_).trans_lt (ht.trans (hx.trans hl))
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hy
  rw [show 3*x*y*z - 2*y^3 = x^2*w by linear_combination -h.cubic, norm_mul,
      norm_pow,hw,mul_one] at sm
  exact sm.false

lemma noPole (ha : Nodes a) (ht : ‖(2:K)‖ < 1)
    {i : Fin 4} (hi : r i ≠ 0) (hl : ‖r i‖ < 1) {c : K}
    (hs : ∀ j, Same (r j) ((a j+c)^2))
    (hg : ZeroCumulants (fun j => (r j)⁻¹) a) : False := by
  let b := fun j => a j + -a i
  have hb : Nodes b := ha.shift ht (by simpa using ha.bound i)
  have hz : b i = 0 := by simp [b]
  have h0 : ‖a i+c‖ < 1 := by
    have h2 := (hs i).symm.lt hl
    rw [norm_pow] at h2
    nlinarith
  have hs' (j) : Same (r j) (b j^2) := by
    have h : Same (a j+c) (b j) := by
      unfold Same b
      rwa [show a j+c-(a j + -a i) = a i+c by ring]
    exact (hs j).trans (h.pow (hb.bound j) 2)
  have hu (j) (hj : j ≠ i) : ‖r j‖ = 1 := by
    have h1 := hb.separated j i hj
    rw [hz,sub_zero] at h1
    exact (hs' j).one (by simp [norm_pow,h1])
  exact poleBalance (translate hg (-a i)) ht (largeTotal hi hl hu)
    (poleRaw hb hz hu (by decide)) (poleRaw hb hz hu (by decide))
    (poleThird hb hz hu hs')

end TransportAudit.Dyadic
