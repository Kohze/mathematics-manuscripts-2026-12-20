import GraphForms
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)

variable {U ι : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable (B : Module.Basis ι ℝ U)
def coor (i : ι) := Complex.ofRealCLM.toLinearMap.comp (B.coord i)

theorem real_linear_form [Fintype ι] (g : U →ₗ[ℝ] ℂ) :
    (fun u => g u) ∈ forms (coor B) 1 := by
  let L := coor B
  have ht := (forms L 1).sum_mem (t := univ)
    (fun i _ => (forms L 1).smul_mem (g (B i)) (linear_form L i))
  convert ht using 1
  funext u
  have h := congrArg g (B.sum_repr u)
  rw [map_sum] at h
  rw [← h,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [map_smul,Complex.real_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

def phases (X : V → E → U) (hx : ∀ i, Continuous (X i)) : Pencil U V E where
  z u i x := Complex.I * (inner ℝ u (X i x) : ℂ)
  cont u i := by have := hx i; fun_prop

variable (X : V → E → U) (hx : ∀ i, Continuous (X i))

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem phase_form [Fintype ι] (i : V) (x : E) :
    (fun u => (phases X hx).z u i x) ∈ forms (coor B) 1 := by
  have h := real_linear_form B (Complex.ofRealCLM.toLinearMap.comp ((innerₗ U) (X i x)))
  convert (forms (coor B) 1).smul_mem Complex.I h using 1
  funext u
  change Complex.I * (inner ℝ u (X i x) : ℂ) =
    Complex.I * (inner ℝ (X i x) u : ℂ)
  rw [real_inner_comm]

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem phase_cap {u : U} (hu : ‖u‖ ≤ 1) (i : V) (x : E) :
    ‖(phases X hx).z u i x‖ ≤ ‖X i x‖ := by
  simp only [phases,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  exact (norm_inner_le_norm u (X i x)).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

variable (Z : Pencil U V E) (H : V → Obs V E)

def rootFamily (U : Type*) (T : Obs V E) : Family U V E :=
  ⟨T.I,fun _ => T.f,fun _ => T.cont⟩

def rowTop (p : ℕ) (s : ℝ) (n : ℕ) (u : U) :=
  ∑ i, accumulate (freq G Z u) (extra (freq G Z u) A p s) n (H i)

def rowLow (n : ℕ) (u : U) :=
  ∑ i, (collect (freq G Z u) n (H i)).1

theorem row_forms [Fintype ι] (p : ℕ) (s : ℝ) (n : ℕ) :
    rowLow G (phases X hx) H n ∈ truncSpace (coor B) n ∧
    rowTop G A (phases X hx) H p s n ∈ forms (coor B) (n+1) := by
  have h (i : V) : (rootFamily U (H i)).degree (coor B) 0 :=
    fun z => constant_form (coor B) (read (H i) z)
  constructor
  · have hm := (truncSpace (coor B) (0+n)).sum_mem (t := univ)
      (fun i _ => low_form G (coor B) _ _ (phase_form B X hx) n (h i))
    rw [zero_add] at hm
    convert hm using 1
    funext u
    rw [Finset.sum_apply]
    rfl
  · have hm := (forms (coor B) (0+(n+1))).sum_mem (t := univ)
      (fun i _ => top_form G A (coor B) _ _ (phase_form B X hx) p s n (h i))
    rw [zero_add] at hm
    convert hm using 1
    funext u
    rw [Finset.sum_apply]
    rfl

theorem row_top_bound (S : LocalShell.Scales) {D L : ℝ} {w : (V → E) → ℝ}
    (hw : Shield G w L) (hw1 : ∀ z, 1 ≤ w z) (hs : ∀ i, 1 ≤ S.s i)
    (hl : 0 ≤ L) (hd : 0 < D)
    (degree : ∀ i, ((G.N i).card:ℝ) ≤ D) (sym : ∀ i j, j ∈ G.N i ↔ i ∈ G.N j)
    (cap : ∀ i e, ‖X i e‖ ≤ (1/D) * A.a i e)
    (single : ∀ i, (H i).I = {i})
    (root : ∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i))
    (n : ℕ) (s : ℝ) (u : U) (hu : ‖u‖ ≤ 1) :
    ‖rowTop G A (phases X hx) H (n+2) s n u‖ ≤
      (1/D) * L * edgeTally (n+2) n * 2^(n+2) * ∑ i, expected G A (n+2 : ℕ) i := by
  let G' := freq G (phases X hx) u
  have hw' : Shield G' w L := ⟨hw.cont,hw.pos,hw.mean,hw.away⟩
  have hb := integer_series G' A S hw' hl hd degree sym
    (fun i e => (phase_cap X hx hu i e).trans (cap i e)) n H rfl single root
  exact (row_extra_le G' A (p := n+2) hs hd hw.cont hw1 s n H).trans
    ((hb.1.le_tsum 0 (fun i _ => sum_nonneg fun j _ =>
      edge_tree_pos G' A S (n+2) hd hw.pos i n (H j))).trans hb.2)

/-- A fixed sampling system works for all rows, scales and graphs. -/
theorem row_top_interpolation [Fintype ι] (n : ℕ) :
    ∃ T : Sampling (forms (coor B) (n+1)), T.size ≤ Fintype.card ι ^ (n+1) ∧
      ∀ (s r : ℝ) (x : U),
        rowTop G A (phases X hx) H (n+2) s n (r • x) =
          (r:ℂ)^(n+1) * ∑ i, rowTop G A (phases X hx) H (n+2) s n (T.site i) *
            T.weight i x := by
  obtain ⟨T,ht,hT⟩ := evaluated_form (coor B) (n+1)
  exact ⟨T,ht,fun s => hT _ (row_forms G A B X hx H (n+2) s n).2⟩

omit [DecidableEq V] in
theorem node_interpolation [Fintype ι] (k : ℕ) :
    ∃ T : Sampling (forms (coor B) k), T.size ≤ Fintype.card ι ^ k ∧
      ∀ (F : Family U V E), F.degree (coor B) k → ∀ (z : V → E) (r : ℝ) (x : U),
        read (F.atU (r • x)) z - mean G (F.atU (r • x)) =
          (r:ℂ)^k * ∑ i, (read (F.atU (T.site i)) z - mean G (F.atU (T.site i))) *
            T.weight i x := by
  obtain ⟨T,ht,hT⟩ := evaluated_form (coor B) k
  exact ⟨T,ht,fun F h z => hT _ (centered_form G (coor B) F h z)⟩

/-- The basis-dependent constant is fixed before the polynomial and its bound. -/
theorem bounded_coefficients [Fintype ι] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ forms (coor B) k, ∀ M : ℝ, 0 ≤ M →
      (∀ u, ‖u‖ ≤ 1 → ‖f u‖ ≤ M) →
      ∃ c : (Fin k → ι) → ℂ, (∀ a, ‖c a‖ ≤ C*M) ∧
        ∀ x, f x = ∑ a, c a * mon (coor B) a x := by
  classical
  obtain ⟨T,_,ht⟩ := interpolation (coor B) k
  choose b hb using fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ
      (v := mon (coor B) (n := k))).mp (T.mem i)
  refine ⟨∑ i, ∑ a, ‖b i a‖,by positivity,?_⟩
  intro f hf M _hm hc
  refine ⟨fun a => ∑ i, f (T.site i) * b i a,?_,?_⟩
  · intro a
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [norm_mul,mul_comm (‖f _‖)]
    exact mul_le_mul (single_le_sum (f := fun a => ‖b i a‖) (fun _ _ => norm_nonneg _)
      (mem_univ a)) (hc _ (T.small i)) (norm_nonneg _) (by positivity)
  intro x
  have eq := congrFun (ht f hf) x
  simp only [reconstruct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eq
  rw [← eq]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin k → ι)))]
  apply sum_congr rfl
  intro i _
  rw [← hb i,Finset.sum_apply,mul_sum]
  exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

/-- The extra coefficient is uniformly controlled for every scale.
The representation uses ordered monomials, which can repeat. -/
theorem row_coefficients [Fintype ι] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Graph μ V E) (A : Marks V E)
      (X : V → E → U) (hx : ∀ i, Continuous (X i)) (H : V → Obs V E)
      (S : LocalShell.Scales) (D L : ℝ) (w : (V → E) → ℝ),
      Shield G w L → (∀ z, 1 ≤ w z) → (∀ i, 1 ≤ S.s i) → 0 ≤ L → 0 < D →
      (∀ i, ((G.N i).card:ℝ) ≤ D) → (∀ i j, j ∈ G.N i ↔ i ∈ G.N j) →
      (∀ i e, ‖X i e‖ ≤ (1/D) * A.a i e) → (∀ i, (H i).I = {i}) →
      (∀ i z, ‖read (H i) z‖ ≤ (1/D) * A.a i (z i)) →
      ∀ s : ℝ, ∃ c : (Fin (n+1) → ι) → ℂ,
        (∀ a, ‖c a‖ ≤ C * ((1/D) * L * edgeTally (n+2) n * 2^(n+2) *
          ∑ i, expected G A (n+2 : ℕ) i)) ∧
        ∀ x, rowTop G A (phases X hx) H (n+2) s n x =
          ∑ a, c a * mon (coor B) a x := by
  obtain ⟨C,hc,h⟩ := bounded_coefficients B (n+1)
  refine ⟨C,hc,?_⟩
  intro G A X hx H S D L w hw hw1 hs hl hd degree sym cap single root s
  have ht := edge_tally_pos (n+2) n
  have hm : 0 ≤ ∑ i, expected G A (n+2 : ℕ) i :=
    sum_nonneg fun i _ => expected_pos G A _ i
  exact h _ (row_forms G A B X hx H (n+2) s n).2 _ (by positivity)
    (row_top_bound G A X hx H S hw hw1 hs hl hd degree sym cap single root n s)

#print axioms real_linear_form
#print axioms phase_form
#print axioms phase_cap
#print axioms row_forms
#print axioms row_top_bound
#print axioms row_top_interpolation
#print axioms node_interpolation
#print axioms bounded_coefficients
#print axioms row_coefficients
end Kernel
