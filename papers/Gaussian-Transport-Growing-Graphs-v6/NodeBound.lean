import WeightedExpectation
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)

def ratioCost (n : ℕ) (r : ℝ) :=
  LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n)

theorem ratio_nonneg {n : ℕ} {r : ℝ} (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1) :
    0 ≤ ratioCost n r := by
  have h : ∀ t : ℝ, 0 < t → 0 ≤ LocalShell.geomCost t :=
    fun t ht => div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ht.le))
  exact add_nonneg (h _ (sub_pos.mpr hr)) (h _ (sub_pos.mpr hl))

def avg (A : Marks V E) (J : Finset V) (D : ℝ) (z : V → E) :=
  (∑ i ∈ J, A.a i (z i)) / D

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem avg_pos (J : Finset V) {D : ℝ} (hd : 0 < D) (z : V → E) :
    0 ≤ avg A J D z := div_nonneg (sum_nonneg fun i _ => A.pos i _) hd.le

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem avg_bound (J : Finset V) {D K p : ℝ} (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p)
    (size : (J.card:ℝ) ≤ K * D) (z : V → E) :
    avg A J D z ^ p ≤ (K ^ (p-1) / D) * raw A p J z := by
  let f := fun j => A.a j (z j)
  have hn := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J (f := f) hp (fun j _ => A.pos j _)
  have hc := Real.rpow_le_rpow (by positivity) size (sub_nonneg.mpr hp)
  have hs : 0 ≤ ∑ j ∈ J, f j ^ p := sum_nonneg fun j _ => Real.rpow_nonneg (A.pos j _) _
  unfold avg
  rw [Real.div_rpow (sum_nonneg fun j _ => A.pos j _) hd.le]
  have hD := Real.rpow_pos_of_pos hd p
  refine le_trans (div_le_div_of_nonneg_right
    (hn.trans (mul_le_mul_of_nonneg_right hc hs)) hD.le) ?_
  rw [Real.mul_rpow hk hd.le,Real.rpow_sub_one hd.ne']
  unfold raw
  unfold f
  exact le_of_eq (by field_simp)

theorem mix_pow (b a : ℝ) (k : ℕ) (p r : ℝ) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (he : p = k + r) :
    b^k * a^r ≤ b^p + a^p := by
  have aux (t : ℝ) (ht : 0 ≤ t) (h1 : b ≤ t) (h2 : a ≤ t) :
      b^k * a^r ≤ t^p := by
    rw [he, Real.rpow_add_of_nonneg ht (by positivity) hr,Real.rpow_natCast]
    exact mul_le_mul (pow_le_pow_left₀ hb h1 _) (Real.rpow_le_rpow ha h2 hr)
      (Real.rpow_nonneg ha _) (pow_nonneg ht _)
  rcases le_total b a with h|h
  · exact (aux a ha h le_rfl).trans (le_add_of_nonneg_left (Real.rpow_nonneg hb _))
  · exact (aux b hb le_rfl h).trans (le_add_of_nonneg_right (Real.rpow_nonneg ha _))

def node (S : LocalShell.Scales) (F : Finset ℕ) (r D : ℝ)
    (n : ℕ) (w : (V → E) → ℝ) (H : Obs V E) (z : V → E) :=
  ‖read H z - mean G H‖ * ∑ i ∈ F,
    boundAt n r (w z) (avg A (H.I.biUnion G.N) D z) (S.s i)

theorem node_bound (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {w : (V → E) → ℝ} (hw : ∀ z, 0 ≤ w z)
    {k n : ℕ} {p r C K D : ℝ} (hp : 1 ≤ p) (he : p = k + r)
    (hc : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 < D)
    (size : ((H.I.biUnion G.N).card:ℝ) ≤ K * D)
    (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1)
    (h : Controlled G A p H k C) (z : V → E) :
    node G A S F r D n w H z ≤
      (6*C*ratioCost n r) * (loadAt G A p H.I z * w z +
      K^(p-1)/D * (raw A p (H.I.biUnion G.N) z * w z)) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hl
  have hk : (k:ℝ) ≤ p := by linarith
  let a := avg A (H.I.biUnion G.N) D z
  have ha : 0 ≤ a := avg_pos A _ hd z
  have hb := rad_pos G A p H.I z
  have hw0 := hw z
  have hc0 := ratio_nonneg hl hr
  have hm := mix_pow _ _ k p r hb ha hr0.le he
  unfold radius at hm
  rw [Real.rpow_inv_rpow (load_pos G A _ _ _) hp0.ne'] at hm
  have bound : radius G A p H.I z ^ k * a ^ r ≤
      loadAt G A p H.I z + K^(p-1)/D * raw A p (H.I.biUnion G.N) z :=
    hm.trans (add_le_add_right (avg_bound A _ hd hK hp size z) _)
  unfold node boundAt
  rw [← mul_sum]
  have hsmall := LocalShell.fractional S F a r ha n hl hr
  have h1 := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2*w z)
  refine le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) ?_
  have h2 := centering G A H hp0 hk hc h z
  refine le_trans (mul_le_mul_of_nonneg_right h2 (by
    change 0 ≤ 2*w z * (a^r * ratioCost n r)
    positivity)) ?_
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left bound
    (by positivity : 0 ≤ (6*C*ratioCost n r)*w z)) (le_of_eq (by ring)))
  unfold ratioCost
  exact le_of_eq (by ring)


def expense (S : LocalShell.Scales) (F : Finset ℕ) (r D : ℝ)
    (n : ℕ) (w : (V → E) → ℝ) (H : Obs V E) :=
  ∫ ω, node G A S F r D n w H (G.X ω) ∂μ

theorem node_integral (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {k n : ℕ} {p r C K D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ p) (he : p = k + r)
    (hc : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 < D)
    (size : ((H.I.biUnion G.N).card:ℝ) ≤ K * D)
    (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1)
    (h : Controlled G A p H k C) :
    expense G A S F r D n w H ≤
      (6*C*ratioCost n r) * (2 * bill G A p H.I * L +
        K^(p-1)/D * (bill G A p (H.I.biUnion G.N) * L)) := by
  have hp0 : 0 < p := by linarith
  have cn : Continuous (node G A S F r D n w H) := by
    have := read_cont H
    have := hw.cont
    have := A.cont
    unfold node boundAt avg
    fun_prop (disch := assumption)
  have c1 : Continuous (loadAt G A p H.I) := (raw_cont A hp0 _).add continuous_const
  have h1 := compact_real G _ (c1.mul hw.cont)
  have h2 := compact_real G _ ((raw_cont A hp0 (H.I.biUnion G.N)).mul hw.cont)
  have h3 := h2.const_mul (K^(p-1)/D)
  refine le_trans (integral_mono (compact_real G _ cn)
    ((h1.add h3).const_mul (6*C*ratioCost n r))
    (fun ω => node_bound G A S F H hw.pos hp he hc hK hd size hl hr h (G.X ω))) ?_
  simp only [Pi.add_apply, integral_const_mul]
  rw [integral_add h1 h3, integral_const_mul]
  have := ratio_nonneg hl hr
  exact mul_le_mul_of_nonneg_left (add_le_add (weighted_load G A hp0 hw _)
    (mul_le_mul_of_nonneg_left (weighted_raw G A hp0 hw _) (by positivity))) (by positivity)

#print axioms ratio_nonneg
#print axioms avg_pos
#print axioms avg_bound
#print axioms mix_pow
#print axioms node_bound
#print axioms node_integral
end Kernel
