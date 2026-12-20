import EndpointPayment
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


def localPay (S : LocalShell.Scales) (p : ℕ) (D : ℝ) (w : (V → E) → ℝ)
    (n : ℕ) (H : Obs V E) (i : ℕ) :=
  (∫ ω, mainPay G A S p D w H n i (G.X ω) ∂μ) +
  ∑ a : Word G H n, ∫ ω, lastPay G A S p D w H a i (G.X ω) ∂μ

def localCost (p n : ℕ) := unitCost p * (10+7*factor p n)

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem local_nonneg (S : LocalShell.Scales) (p : ℕ) {D : ℝ} (hd : 0 < D)
    {w : (V → E) → ℝ} (hw : ∀ z, 0 ≤ w z) (n : ℕ) (H : Obs V E) (i : ℕ) :
    0 ≤ localPay G A S p D w n H i := by
  apply add_nonneg
  · apply integral_nonneg
    intro ω
    have := hw (G.X ω)
    have : 0 ≤ edgeBound n (radius G A p H.I (G.X ω)) (nearAvg G A D H (G.X ω)) (S.s i) :=
      edge_pos _ _ (avg_pos A _ hd _) (S.pos i)
    unfold mainPay
    positivity
  apply sum_nonneg
  intro a _
  apply integral_nonneg
  intro ω
  have := hw (G.X ω)
  have := S.pos i
  have : 0 ≤ nearAvg G A D (child G H a) (G.X ω) := avg_pos A _ hd _
  simp only [lastPay]
  split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
theorem local_budget (S : LocalShell.Scales) (F : Finset ℕ) {p : ℕ} {D L : ℝ}
    {w : (V → E) → ℝ} (hw : Shield G w L)
    (hl : 0 ≤ L) (hd : 0 < D) (degree : ∀ i, ((G.N i).card:ℝ) ≤ D)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : Obs V E) {k : ℕ} {C : ℝ}
    (he : p = k+1+(n+1)) (hc : 0 ≤ C) (size : H.I.card ≤ k+1)
    (h : Controlled G A p H (k+1) C) :
    ∑ i ∈ F, localPay G A S p D w n H i ≤
      C * L * localCost p n * vmass (spread G.N D (expected G A p) (n+2)) H.I := by
  have hp : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hp0 : 0 ≤ (p:ℝ) := by positivity
  have hs := degree_bound hd degree (I := H.I) (K := p) (Nat.cast_le.mpr (by omega))
  have hm := expected_pos G A p
  have hu : 0 ≤ unitCost p := by unfold unitCost; positivity
  have top := charge_bound G A F H.I (mainPay G A S p D w H n) hw hp hd
    (by positivity : 0 ≤ 10*C) hl hs (main_cont G A S hw.cont H n)
    (main_sum G A S F H he hc hd hw.pos h)
  have top' := top.trans (mul_le_mul_of_nonneg_left
    (spread_mono G.N hd hm H.I (show 1 ≤ n+2 by omega)) (by positivity))
  have childSize (a : Word G H n) : ((child G H a).I.card:ℝ) ≤ p := by
    have := (child_support G H a).1
    exact Nat.cast_le.mpr (by omega)
  have sub (a : Word G H n) :=
    charge_bound G A F (child G H a).I (lastPay G A S p D w H a) hw hp hd
      (by positivity : 0 ≤ 7*C*(1/D)^(n+1)) hl (degree_bound hd degree (childSize a))
      (last_cont G A S hw.cont H a) (terminal_sum G A S F H he hc hd hw.pos phase h a)
  have hb := word_budget G H n (show 1 ≤ n+1 by omega) hm hd hp0 hs
  have hmul := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 7*C*L*unitCost p)
  rw [mul_sum] at hmul
  unfold localPay
  rw [sum_add_distrib,sum_comm (s := F) (t := (univ : Finset (Word G H n)))]
  refine le_trans (add_le_add top' (sum_le_sum fun a _ => sub a)) ?_
  refine le_trans ?_ ((add_le_add (le_refl (10*C*L*unitCost p * vmass (spread G.N D (expected G A p) (n+2)) H.I)) hmul).trans_eq ?_)
  · apply add_le_add le_rfl
    exact sum_le_sum fun a _ => le_of_eq (by ring)
  · unfold localCost
    ring

#print axioms local_nonneg
#print axioms local_budget
end Kernel
