import IntegerExpansion
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

/-- At each outcome one may choose different normalized kernels.
Only the resulting real integrands must be measurable. -/
def EndpointFit (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (M p : ℕ) (D : ℝ) (w : (V → E) → ℝ) (s : ℝ) (n : ℕ) (H : Obs V E) (t : ℝ) : Prop :=
  ∃ (u : Ω → ℝ) (v : Word G H n → Ω → ℝ),
    AEStronglyMeasurable u μ ∧ (∀ a, AEStronglyMeasurable (v a) μ) ∧
    (∀ ω, let z := G.X ω
          let b := radius G A p H.I z
          let y := nearAvg G A D H z
          ∃ l h : ℝ, FitsKernel U M n ((n+1:ℕ):ℝ) s y (w z) l ∧
            FitsKernel U M (n+1) ((n+1:ℕ):ℝ) s y (w z) h ∧
            ‖u ω‖ ≤ ‖read H z - mean G H‖ * ((1-gate (s*b))*l + gate (s*b)*h)) ∧
    (∀ a ω, let z := G.X ω
            let Z := lastWord G A p s H a
            ∃ x : ℝ, FitsKernel U M 0 0 s (nearAvg G A D (child G H a) z) (w z) x ∧
              ‖v a ω‖ ≤ ‖read Z z - mean G Z‖ * x) ∧
    t = (∫ ω, u ω ∂μ) + ∑ a, ∫ ω, v a ω ∂μ

omit [IsProbabilityMeasure μ] in
theorem dominated_cost {u g : Ω → ℝ} (hu : AEStronglyMeasurable u μ)
    (hg : Integrable g μ) (h : ∀ ω, ‖u ω‖ ≤ g ω) :
    ‖∫ ω, u ω ∂μ‖ ≤ ∫ ω, g ω ∂μ := by
  have hi := hg.mono' hu (ae_of_all _ h)
  exact (norm_integral_le_integral_norm u).trans (integral_mono hi.norm hg h)

variable {S : LocalShell.Scales} {D : ℝ} {w : (V → E) → ℝ} {p M : ℕ}

theorem fit_le {i n : ℕ} (hs : 1 ≤ S.s i) (hw : Continuous w)
    (hw0 : ∀ z, 0 ≤ w z) {H : Obs V E} {t : ℝ}
    (h : EndpointFit G A U M p D w (S.s i) n H t) :
    ‖t‖ ≤ localPay G A S p D w n H i := by
  obtain ⟨u,v,hu,hv,hm,hl,rfl⟩ := h
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · apply dominated_cost hu (compact_real G _ (main_cont G A S hw H n i))
    intro ω
    obtain ⟨l,r,h1,h2,h3⟩ := hm ω
    refine h3.trans ((mul_le_mul_of_nonneg_left (edge_kernel
      (radius G A p H.I (G.X ω)) hs (hw0 _) h1 h2) (norm_nonneg _)).trans_eq ?_)
    unfold mainPay
    ring
  apply sum_le_sum
  intro a _
  apply dominated_cost (hv a) (compact_real G _ (last_cont G A S hw H a i))
  intro ω
  obtain ⟨x,hx,hv'⟩ := hl a ω
  have hb := kernel_cap hs hx
  simp only [boundAt,Real.rpow_zero,div_one,pow_zero] at hb
  have hg := hw0 (G.X ω)
  have ht := hb.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  refine hv'.trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_)
  simp only [lastPay,add_mul]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg ?_ hg))
  · exact le_of_eq (by ring)
  · split_ifs <;> positivity

theorem integer_kernel_series (S : LocalShell.Scales) {L : ℝ} (hw : Shield G w L)
    (hs : ∀ i, 1 ≤ S.s i) (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (n : ℕ) (H : V → Obs V E) (he : p = n+2)
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i))
    (f : ℕ → ℕ → Obs V E → ℝ)
    (fit : ∀ j t T, EndpointFit G A U M p D w (S.s j) t T (f j t T)) :
    let u := fun j : ℕ => ∑ i, ‖accumulate G (f j) n (H i)‖
    Summable u ∧ ∑' j, u j ≤
      (1/D) * L * edgeTally p n * 2^(n+2) * ∑ i, expected G A p i := by
  have hb := integer_series G A S hw hl hd degree sym phase n H he single root
  apply ShellMoment.infinite
  · exact fun _ => sum_nonneg fun _ _ => norm_nonneg _
  intro F
  refine le_trans ?_ ((hb.1.sum_le_tsum F (fun i _ =>
    sum_nonneg fun _ _ => edge_tree_pos G A S p hd hw.pos i n _)).trans hb.2)
  exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
    accumulate_le G A j (fun t T => fit_le G A (hs j) hw.cont hw.pos (fit j t T)) n (H i)

#print axioms dominated_cost
#print axioms fit_le
#print axioms integer_kernel_series
end Kernel
