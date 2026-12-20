import EndpointLocal
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


def edgeTree (S : LocalShell.Scales) (p : ℕ) (D : ℝ) (w : (V → E) → ℝ)
    (i n : ℕ) (H : Obs V E) : ℝ :=
  localPay G A S p D w n H i +
  ∑ j : Fin n, ∑ a : Word G H j.val,
    edgeTree S p D w i (n - (j.val+1)) (child G H a)
termination_by n
decreasing_by omega

def edgeTally (p n : ℕ) : ℝ :=
  localCost p n +
    ∑ j : Fin n, 3 * edgeTally p (n-(j.val+1)) * factor p j.val
termination_by n
decreasing_by omega

theorem edge_tally_pos (p n : ℕ) : 0 ≤ edgeTally p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [edgeTally]
    apply add_nonneg
    · unfold localCost unitCost factor
      positivity
    apply sum_nonneg
    intro j _
    have := ih (n-(j.val+1)) (by omega)
    unfold factor
    positivity

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem edge_tree_pos (S : LocalShell.Scales) (p : ℕ) {D : ℝ} (hd : 0 < D)
    {w : (V → E) → ℝ} (hw : ∀ z, 0 ≤ w z) (i n : ℕ) (H : Obs V E) :
    0 ≤ edgeTree G A S p D w i n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [edgeTree]
    exact add_nonneg (local_nonneg G A S p hd hw _ _ _)
      (sum_nonneg fun j _ => sum_nonneg fun a _ => ih _ (by omega) _)

set_option maxHeartbeats 1000000 in
theorem edge_tree_budget (S : LocalShell.Scales) (F : Finset ℕ)
    {p : ℕ} {D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : Obs V E) {k : ℕ} {C : ℝ}
    (he : p = k+1+(n+1)) (hc : 0 ≤ C) (size : H.I.card ≤ k+1)
    (h : Controlled G A p H (k+1) C) :
    ∑ i ∈ F, edgeTree G A S p D w i n H ≤
      C * L * edgeTally p n * vmass (spread G.N D (expected G A p) (n+2)) H.I := by
  induction n using Nat.strong_induction_on generalizing H k C with
  | h n ih =>
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
    have hk : ((k+1:ℕ):ℝ) ≤ p := Nat.cast_le.mpr (by omega)
    have hs := degree_bound hd degree ((Nat.cast_le.mpr size).trans hk)
    conv_lhs => arg 2; ext i; rw [edgeTree]
    rw [sum_add_distrib,edgeTally,mul_add,add_mul,mul_sum,sum_mul]
    refine add_le_add (local_budget G A S F hw hl hd degree phase n H he hc size h) ?_
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_comm]
    let t := n - (j.val+1)
    have ht' : t < n := by unfold t; omega
    have he' : p = (k+(j.val+1))+1+(t+1) := by unfold t; omega
    have recBound (a : Word G H j.val) :=
      ih t ht' (child G H a) he' (by positivity : 0 ≤ 3*C*(1/D)^(j.val+1))
        (by have := (child_support G H a).1; omega)
        (by
          rw [show k+(j.val+1)+1 = k+1+(j.val+1) by omega]
          exact child_control G A H hp0 hk hc (by positivity) phase h a)
    refine le_trans (sum_le_sum (fun a _ => recBound a)) ?_
    have hb := word_budget G H j.val (show t+2 ≤ n+1 by omega)
      (expected_pos G A p) hd hp0.le hs
    have := edge_tally_pos p t
    have hmul := mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 3*C*L*edgeTally p t)
    rw [mul_sum] at hmul
    refine le_trans ?_ (hmul.trans_eq (by unfold t; ring))
    exact sum_le_sum fun a _ => le_of_eq (by ring)

theorem integer_series (S : LocalShell.Scales) {p : ℕ} {D L : ℝ} {w : (V → E) → ℝ}
    (hw : Shield G w L) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : V → Obs V E) (he : p = n+2)
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i)) :
    let u := fun j : ℕ => ∑ i, edgeTree G A S p D w j n (H i)
    Summable u ∧ ∑' j, u j ≤
      (1/D) * L * edgeTally p n * 2^(n+2) * ∑ i, expected G A p i := by
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have h (i : V) : Controlled G A p (H i) 1 (1/D) := by
    intro z
    rw [pow_one]
    exact (root i z).trans (mul_le_mul_of_nonneg_left
      (mark_le G A hp0 _ z (by rw [single]; simp)) (by positivity))
  apply ShellMoment.infinite
  · exact fun j => sum_nonneg fun i _ => edge_tree_pos G A S p hd hw.pos j n _
  intro F
  rw [sum_comm]
  have hi (i : V) := edge_tree_budget G A S F hw hl hd degree phase n (H i)
    (show p = 0+1+(n+1) by omega) (by positivity) (by rw [single]; simp) (h i)
  refine le_trans (sum_le_sum (fun i _ => hi i)) ?_
  simp only [single,vmass,sum_singleton,← mul_sum]
  have := edge_tally_pos p n
  rw [mul_assoc _ (2^(n+2) : ℝ)]
  exact mul_le_mul_of_nonneg_left (total_spread hd (expected_pos G A p) sym degree (n+2))
    (by positivity)

#print axioms edge_tally_pos
#print axioms edge_tree_pos
#print axioms edge_tree_budget
#print axioms integer_series
end Kernel
