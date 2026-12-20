import IntegerSeries
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


def accumulate {B : Type*} [AddCommMonoid B] (f : ℕ → Obs V E → B) (n : ℕ)
    (H : Obs V E) : B :=
  f n H + ∑ j : Fin n, ∑ a : Word G H j.val,
    accumulate f (n - (j.val+1)) (child G H a)
termination_by n
decreasing_by omega

def extra (p : ℕ) (s : ℝ) (n : ℕ) (H : Obs V E) :=
  ∑ a : Word G H n, mean G (lastWord G A p s H a)

def rest (p : ℕ) (s : ℝ) (n : ℕ) (H : Obs V E) :=
  (∫ ω, blend G A p s H n (G.X ω) ∂μ) +
    ∑ a : Word G H n, error G (lastWord G A p s H a) 0

theorem error_tree (p : ℕ) (s : ℝ) (n : ℕ) (H : Obs V E) :
    (collect G n H).2 =
      accumulate G (extra G A p s) n H * wave G + accumulate G (rest G A p s) n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [collect,accumulate,accumulate]
    simp only [Prod.snd_add,Prod.snd_sum,add_mul,sum_mul]
    have aux : (∑ j : Fin n, ∑ a : Word G H j.val,
        (collect G (n-(j.val+1)) (child G H a)).2) =
        (∑ j : Fin n, ∑ a : Word G H j.val,
          accumulate G (extra G A p s) (n-(j.val+1)) (child G H a) * wave G) +
        (∑ j : Fin n, ∑ a : Word G H j.val,
          accumulate G (rest G A p s) (n-(j.val+1)) (child G H a)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_add_distrib]
      exact sum_congr rfl fun a _ => ih _ (by omega) _
    rw [aux,extraction G A p s H n]
    unfold extra rest
    ring

theorem integer_expansion (p : ℕ) (s : ℝ) (n : ℕ) (H : V → Obs V E) :
    (∫ ω, (∑ i, read (H i) (G.X ω)) * Complex.exp (Y G (G.X ω)) ∂μ) =
      ((∑ i, (collect G n (H i)).1) + ∑ i, accumulate G (extra G A p s) n (H i)) *
        wave G + ∑ i, accumulate G (rest G A p s) n (H i) := by
  rw [row_expansion G n H]
  simp_rw [error_tree G A p s]
  rw [sum_add_distrib,← sum_mul,add_mul,add_assoc]

variable {S : LocalShell.Scales} {D : ℝ} {w : (V → E) → ℝ} {p : ℕ}

theorem extra_le (hs : ∀ i, 1 ≤ S.s i) (hd : 0 < D) (hw : Continuous w)
    (hw1 : ∀ z, 1 ≤ w z) (s : ℝ) (n : ℕ) (H : Obs V E) :
    ‖extra G A p s n H‖ ≤ localPay G A S p D w n H 0 := by
  have hw0 (z) := zero_le_one.trans (hw1 z)
  have main : 0 ≤ ∫ ω, mainPay G A S p D w H n 0 (G.X ω) ∂μ := by
    apply integral_nonneg
    intro ω
    have := hw0 (G.X ω)
    have : 0 ≤ edgeBound n (radius G A p H.I (G.X ω)) (nearAvg G A D H (G.X ω)) (S.s 0) :=
      edge_pos _ _ (avg_pos A _ hd _) (zero_lt_one.trans_le (hs 0))
    unfold mainPay
    positivity
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (le_add_of_nonneg_left main))
  apply sum_le_sum
  intro a _
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (compact_int G _ (read_cont (lastWord G A p s H a))).norm
    (compact_real G _ (last_cont G A S hw H a 0)) ?_)
  intro ω
  let z := G.X ω
  refine le_trans (last_coeff G A p s H a z) ?_
  simp only [lastPay,ite_true]
  have hz : 0 ≤ nearAvg G A D (child G H a) (G.X ω) := avg_pos A _ hd _
  have := S.pos 0
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_mul_of_one_le_right (by positivity) (hw1 _))

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem accumulate_le {B : Type*} [NormedAddCommGroup B] {f : ℕ → Obs V E → B}
    (i : ℕ) (h : ∀ n H, ‖f n H‖ ≤ localPay G A S p D w n H i)
    (n : ℕ) (H : Obs V E) :
    ‖accumulate G f n H‖ ≤ edgeTree G A S p D w i n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [accumulate,edgeTree]
    apply (norm_add_le _ _).trans
    apply add_le_add (h n H)
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun a _ => ih _ (by omega) _

theorem row_extra_le (hs : ∀ i, 1 ≤ S.s i) (hd : 0 < D) (hw : Continuous w)
    (hw1 : ∀ z, 1 ≤ w z) (s : ℝ) (n : ℕ) (H : V → Obs V E) :
    ‖∑ i, accumulate G (extra G A p s) n (H i)‖ ≤
      ∑ i, edgeTree G A S p D w 0 n (H i) :=
  (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    accumulate_le G A 0 (extra_le G A hs hd hw hw1 s) n (H i))

#print axioms error_tree
#print axioms integer_expansion
#print axioms extra_le
#print axioms accumulate_le
#print axioms row_extra_le
end Kernel
