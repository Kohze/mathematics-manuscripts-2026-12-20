import EndpointExtraction
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


def unitCost (p : ℕ) := 6 * (2 + (p:ℝ)^((p:ℝ)-1))

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem radius_power (I : Finset V) {p : ℕ} (hp : 0 < (p:ℝ)) (z : V → E) :
    radius G A p I z ^ p = loadAt G A p I z := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_inv_rpow (load_pos G A _ _ _) hp.ne'

theorem charge_bound (F : Finset ℕ) (I : Finset V) (u : ℕ → (V → E) → ℝ)
    {p : ℕ} {D C L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ (p:ℝ)) (hd : 0 < D) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (size : ((I.biUnion G.N).card:ℝ) ≤ p * D)
    (hu : ∀ i, Continuous (u i))
    (h : ∀ z, ∑ i ∈ F, u i z ≤ 6*C * (radius G A p I z ^ p +
      avg A (I.biUnion G.N) D z ^ p) * w z) :
    (∑ i ∈ F, ∫ ω, u i (G.X ω) ∂μ) ≤
      C * L * unitCost p * vmass (spread G.N D (expected G A p) 1) I := by
  have hp0 : 0 < (p:ℝ) := by linarith
  let J := I.biUnion G.N
  have hn := fun i (_ : i ∈ F) => compact_real G _ (hu i)
  rw [← integral_finsetSum F hn]
  have h1 := compact_real G _ (((raw_cont A hp0 I).add
    (continuous_const (y := bill G A p I))).mul hw.cont)
  have h2 := compact_real G _ ((raw_cont A hp0 J).mul hw.cont)
  let B := (p:ℝ)^((p:ℝ)-1)/D
  have hB : 0 ≤ B := by unfold B; positivity
  have h3 := h2.const_mul B
  have point (z : V → E) : ∑ i ∈ F, u i z ≤
      6*C * (loadAt G A p I z * w z + B * (raw A p J z * w z)) := by
    have hh := h z
    rw [radius_power G A I hp0,← Real.rpow_natCast (avg _ _ _ _)] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (avg_bound A _ hd hp0.le hp size z) (loadAt G A p I z))
      (by positivity : 0 ≤ 6*C)) (hw.pos z)).trans_eq ?_)
    unfold B J
    ring
  refine le_trans (integral_mono (integrable_finsetSum F hn)
    ((h1.add h3).const_mul (6*C)) (fun ω => point (G.X ω))) ?_
  simp only [Pi.add_apply, integral_const_mul]
  rw [integral_add h1 h3, integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (weighted_load G A hp0 hw I)
    (mul_le_mul_of_nonneg_left (weighted_raw G A hp0 hw J) hB)) (by positivity : 0 ≤ 6*C)) ?_
  rw [bill_eq G A hp0,bill_eq G A hp0]
  have hm := expected_pos G A p
  have hh := budget_algebra hp0 hd hl hc (show (0:ℝ) ≤ 1 by norm_num)
    (vmass_pos hm _) (vmass_pos hm _) (spread_step G.N hd hm I 0)
  simpa only [mul_one,unitCost,B,J,spread,vmass] using hh

#print axioms radius_power
#print axioms charge_bound
end Kernel
