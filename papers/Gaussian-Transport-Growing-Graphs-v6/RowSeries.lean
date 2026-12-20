import TreeBudget
open scoped SchwartzMap FourierTransform
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem node_cont (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {w : (V → E) → ℝ} (hw : Continuous w) (r D : ℝ) (n : ℕ) :
    Continuous (node G A S F r D n w H) := by
  have := read_cont H
  have := A.cont
  unfold node boundAt avg
  fun_prop (disch := assumption)

theorem expense_add (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {w : (V → E) → ℝ} (hw : Continuous w) (r D : ℝ) (n : ℕ) :
    ∑ i ∈ F, expense G A S {i} r D n w H = expense G A S F r D n w H := by
  unfold expense
  rw [← integral_finsetSum F (fun i _ => compact_real G _
    (node_cont G A S {i} H hw r D n))]
  simp only [node,sum_singleton,mul_sum]

theorem tree_add (S : LocalShell.Scales) (F : Finset ℕ)
    {w : (V → E) → ℝ} (hw : Continuous w) (θ D : ℝ) (n : ℕ) (H : Obs V E) :
    ∑ i ∈ F, treeExpense G A S {i} θ D w n H = treeExpense G A S F θ D w n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    conv_lhs => arg 2; ext i; rw [treeExpense]
    rw [treeExpense]
    rw [sum_add_distrib,expense_add G A S F H hw,sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => ih _ (by omega) _

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem tree_pos (S : LocalShell.Scales) (F : Finset ℕ)
    {w : (V → E) → ℝ} (hw : ∀ z, 0 ≤ w z) (θ : ℝ) {D : ℝ} (hd : 0 < D)
    (n : ℕ) (H : Obs V E) : 0 ≤ treeExpense G A S F θ D w n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [treeExpense]
    refine add_nonneg (integral_nonneg fun ω => ?_) (sum_nonneg fun j _ =>
      sum_nonneg fun a _ => ih _ (by omega) _)
    apply mul_nonneg (norm_nonneg _)
    apply sum_nonneg
    intro i _
    have := S.pos i
    have := hw (G.X ω)
    have := avg_pos A (H.I.biUnion G.N) hd (G.X ω)
    unfold boundAt
    positivity


theorem row_series (S : LocalShell.Scales)
    {p θ D L : ℝ} {w : (V → E) → ℝ} (hw : Shield G w L)
    (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : V → Obs V E) (he : p = 1 + (n+θ : ℝ))
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i)) :
    let u := fun j : ℕ => ∑ i, treeExpense G A S {j} θ D w n (H i)
    Summable u ∧ ∑' j, u j ≤
      (1/D) * L * tally p θ n * 2^(n+1) * ∑ i, expected G A p i := by
  apply ShellMoment.infinite
  · exact fun j => sum_nonneg fun i _ => tree_pos G A S _ hw.pos θ hd n _
  intro F
  rw [sum_comm]
  simp_rw [tree_add G A S F hw.cont]
  exact row_budget G A S F hw hp hθ ht hl hd degree sym phase n H he single root

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

/-- At each scale, the selected nonnegative cost is bounded by the
normalized inverse transform for an admissible profile and shift. -/
def FitsKernel (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (M n : ℕ) (r s A C v : ℝ) : Prop :=
  0 ≤ v ∧ ∃ (ψ : 𝓢(U,ℂ)) (Y W : U) (B : ℝ),
    ‖W‖ ≤ A ∧ A ≤ B ∧ cost volume (𝓕⁻ ψ) Y M n B ≤ C ∧
    v ≤ (∫ z, ‖poly Y M s z • 𝓕⁻ (remFun ψ (s • W) n) z‖) / s^r

theorem kernel_cap {M n : ℕ} {r s A C v : ℝ} (hs : 1 ≤ s)
    (h : FitsKernel U M n r s A C v) : v ≤ boundAt n r C A s := by
  obtain ⟨_,ψ,Y,W,B,hw,ha,hc,hv⟩ := h
  exact hv.trans (uniform_bound ψ Y W M n r C A B s hs hw ha hc)

def costTree (v : ℕ → Obs V E → ℕ → Ω → ℝ) (i n : ℕ) (H : Obs V E) : ℝ :=
  (∫ ω, ‖read H (G.X ω) - mean G H‖ * v n H i ω ∂μ) +
    ∑ j : Fin n, ∑ a : Word G H j.val,
      costTree v i (n - (j.val+1)) (child G H a)
termination_by n
decreasing_by omega

variable {S : LocalShell.Scales} {θ D c : ℝ} {M : ℕ} {w : (V → E) → ℝ}
  {v : ℕ → Obs V E → ℕ → Ω → ℝ}

theorem cost_bounds (hs : ∀ i, 1 ≤ S.s i) (hw : Continuous w)
    (meas : ∀ n H i, AEStronglyMeasurable (v n H i) μ)
    (fit : ∀ n H i ω, FitsKernel U M n (n+θ) (S.s i)
      (avg A (H.I.biUnion G.N) D (G.X ω)) (c*w (G.X ω)) (v n H i ω))
    (i n : ℕ) (H : Obs V E) :
    0 ≤ costTree G v i n H ∧ costTree G v i n H ≤ c * treeExpense G A S {i} θ D w n H := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [costTree,treeExpense,mul_add,mul_sum]
    constructor
    · exact add_nonneg (integral_nonneg fun ω => mul_nonneg (norm_nonneg _) (fit n H i ω).1)
        (sum_nonneg fun j _ => sum_nonneg fun a _ => (ih _ (by omega) _).1)
    apply add_le_add
    · unfold expense
      rw [← integral_const_mul]
      have hdom (ω : Ω) : ‖read H (G.X ω) - mean G H‖ * v n H i ω ≤
          c * node G A S {i} (n+θ) D n w H (G.X ω) := by
        refine (mul_le_mul_of_nonneg_left (kernel_cap (hs i) (fit n H i ω)) (norm_nonneg _)).trans ?_
        simp only [node,sum_singleton,boundAt]
        exact le_of_eq (by ring)
      have hi := (compact_real G _ (node_cont G A S {i} H hw (n+θ) D n)).const_mul c
      have ha : Measurable (fun ω => ‖read H (G.X ω) - mean G H‖) := (((read_cont H).measurable.comp G.meas).sub measurable_const).norm
      exact integral_mono (hi.mono' (ha.aestronglyMeasurable.mul (meas n H i))
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (fit n H i ω).1)]
          exact hdom ω)) hi hdom
    apply sum_le_sum
    intro j _
    rw [mul_sum]
    exact sum_le_sum fun a _ => (ih _ (by omega) _).2

theorem kernel_series (S : LocalShell.Scales) {p θ D L : ℝ} {w : (V → E) → ℝ}
    (hs : ∀ i, 1 ≤ S.s i) (hc : 0 ≤ c)
    (meas : ∀ n H i, AEStronglyMeasurable (v n H i) μ)
    (fit : ∀ n H i ω, FitsKernel U M n (n+θ) (S.s i)
      (avg A (H.I.biUnion G.N) D (G.X ω)) (c*w (G.X ω)) (v n H i ω))
    (hw : Shield G w L)
    (hp : 1 ≤ p) (hθ : 0 < θ) (ht : θ < 1) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : V → Obs V E) (he : p = 1 + (n+θ : ℝ))
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i)) :
    let u := fun j : ℕ => ∑ i, costTree G v j n (H i)
    Summable u ∧ ∑' j, u j ≤
      c * ((1/D) * L * tally p θ n * 2^(n+1) * ∑ i, expected G A p i) := by
  have hb := cost_bounds G A hs hw.cont meas fit
  apply ShellMoment.infinite
  · exact fun j => sum_nonneg fun i _ => (hb j n (H i)).1
  intro F
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun i _ => (hb j n (H i)).2) ?_
  simp_rw [← mul_sum]
  rw [sum_comm]
  simp_rw [tree_add G A S F hw.cont]
  exact mul_le_mul_of_nonneg_left
    (row_budget G A S F hw hp hθ ht hl hd degree sym phase n H he single root) hc

#print axioms node_cont
#print axioms expense_add
#print axioms tree_add
#print axioms tree_pos
#print axioms row_series
#print axioms kernel_cap
#print axioms cost_bounds
#print axioms kernel_series
end Kernel
