import WordsCost
import NodeBound
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


def treeExpense (S : LocalShell.Scales) (F : Finset ℕ) (θ D : ℝ)
    (w : (V → E) → ℝ) (n : ℕ) (H : Obs V E) : ℝ :=
  expense G A S F (n+θ) D n w H +
    ∑ j : Fin n, ∑ a : Word G H j.val,
      treeExpense S F θ D w (n - (j.val+1)) (child G H a)
termination_by n
decreasing_by omega

def toll (p θ : ℝ) (n : ℕ) := 6 * ratioCost n (n+θ) * (2+p^(p-1))

def tally (p θ : ℝ) (n : ℕ) : ℝ :=
  toll p θ n +
    ∑ j : Fin n, 3 * tally p θ (n-(j.val+1)) * factor p j.val
termination_by n
decreasing_by omega

theorem tally_pos {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) (ht : θ < 1)
    (n : ℕ) : 0 ≤ tally p θ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [tally]
    apply add_nonneg
    · have := ratio_nonneg (n := n) (r := n+θ) (by linarith) (by linarith)
      unfold toll
      positivity
    apply sum_nonneg
    intro j _
    have := ih (n-(j.val+1)) (by omega)
    unfold factor
    positivity

theorem budget_algebra {x y z p L C D R : ℝ} (hp : 0 < p) (hd : 0 < D)
    (hl : 0 ≤ L) (hc : 0 ≤ C) (hr : 0 ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : x + y / D ≤ z) :
    6*C*R*(2*x*L + p^(p-1)/D*(y*L)) ≤ C*L*(6*R*(2+p^(p-1)))*z := by
  have h1 := (le_add_of_nonneg_right (div_nonneg hy hd.le)).trans hb
  have h2 := (le_add_of_nonneg_left hx).trans hb
  have h := add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p^(p-1)))
  have ht := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*C*R*L)
  exact le_trans (le_of_eq (by ring)) (ht.trans_eq (by ring))

theorem node_budget (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {k n : ℕ} {p θ C D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ p) (he : p = k + (n+θ : ℝ)) (hθ : 0 < θ) (ht : θ < 1)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hd : 0 < D)
    (size : ((H.I.biUnion G.N).card:ℝ) ≤ p * D)
    (h : Controlled G A p H k C) :
    expense G A S F (n+θ) D n w H ≤
      C * L * toll p θ n * vmass (spread G.N D (expected G A p) (n+1)) H.I := by
  have hp0 : 0 < p := by linarith
  have hm := expected_pos G A p
  have hb := (spread_step G.N hd hm H.I 0).trans
    (spread_mono G.N hd hm H.I (show 0+1 ≤ n+1 by omega))
  refine le_trans (node_integral G A S F H hw hp he hc hp0.le hd size
    (by linarith) (by linarith) h) ?_
  rw [bill_eq G A hp0,bill_eq G A hp0]
  exact budget_algebra hp0 hd hl hc (ratio_nonneg (by linarith) (by linarith))
    (vmass_pos hm _) (vmass_pos hm _) hb

set_option maxHeartbeats 1000000 in
theorem tree_budget (S : LocalShell.Scales) (F : Finset ℕ)
    {p θ D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : Obs V E) {k : ℕ} {C : ℝ}
    (he : p = k + (n+θ : ℝ)) (hc : 0 ≤ C) (size : H.I.card ≤ k)
    (h : Controlled G A p H k C) :
    treeExpense G A S F θ D w n H ≤
      C * L * tally p θ n * vmass (spread G.N D (expected G A p) (n+1)) H.I := by
  induction n using Nat.strong_induction_on generalizing H k C with
  | h n ih =>
    have hp0 : 0 < p := by linarith
    have hk : (k:ℝ) ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs := degree_bound hd degree ((Nat.cast_le.mpr size).trans hk)
    rw [treeExpense,tally,mul_add,add_mul,mul_sum,sum_mul]
    refine add_le_add (node_budget G A S F H hw hp he hθ ht hc hl hd hs h) ?_
    apply sum_le_sum
    intro j _
    let t := n - (j.val+1)
    have ht' : t < n := by unfold t; omega
    have he' : p = ((k+(j.val+1):ℕ):ℝ) + ((t:ℝ)+θ) := by
      unfold t
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have recBound (a : Word G H j.val) :=
      ih t ht' (child G H a) he' (by positivity : 0 ≤ 3*C*(1/D)^(j.val+1))
        ((child_support G H a).1.trans (Nat.add_le_add_right size _))
        (child_control G A H hp0 hk hc (by positivity) phase h a)
    refine le_trans (sum_le_sum (fun a _ => recBound a)) ?_
    have hb := word_budget G H j.val (show t+1 ≤ n by omega)
      (expected_pos G A p) hd hp0.le hs
    have := tally_pos hp0 hθ ht t
    have hmul := mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 3*C*L*tally p θ t)
    rw [mul_sum] at hmul
    refine le_trans ?_ (hmul.trans_eq (by unfold t; ring))
    exact sum_le_sum fun a _ => le_of_eq (by ring)

theorem row_budget (S : LocalShell.Scales) (F : Finset ℕ)
    {p θ D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : V → Obs V E) (he : p = 1 + (n+θ : ℝ))
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i)) :
    (∑ i, treeExpense G A S F θ D w n (H i)) ≤
      (1/D) * L * tally p θ n * 2^(n+1) * ∑ i, expected G A p i := by
  have hp0 : 0 < p := by linarith
  have h (i : V) : Controlled G A p (H i) 1 (1/D) := by
    intro z
    rw [pow_one]
    exact (root i z).trans (mul_le_mul_of_nonneg_left
      (mark_le G A hp0 _ z (by rw [single]; simp)) (by positivity))
  have hi (i : V) := tree_budget G A S F hw hp hθ ht hl hd degree phase n (H i)
    (by simpa using he : p = ((1 : ℕ):ℝ) + (n+θ : ℝ)) (by positivity)
    (by rw [single]; simp) (h i)
  refine le_trans (sum_le_sum (fun i _ => hi i)) ?_
  simp only [single,vmass,sum_singleton,← mul_sum]
  have := tally_pos hp0 hθ ht n
  rw [mul_assoc _ (2^(n+1) : ℝ)]
  exact mul_le_mul_of_nonneg_left (total_spread hd (expected_pos G A p) sym degree (n+1))
    (by positivity)

#print axioms tally_pos
#print axioms budget_algebra
#print axioms node_budget
#print axioms tree_budget
#print axioms row_budget
end Kernel
