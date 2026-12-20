import LocalDeletion
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Graph (μ : Measure Ω) (V E : Type*) [TopologicalSpace E] [MeasurableSpace E] where
  N : V → Finset V
  refl : ∀ i, i ∈ N i
  X : Ω → V → E
  meas : Measurable X
  sep : LocalDeletion.Separated μ (fun i ω => X ω i) N
  phase : V → E → ℂ
  cont : ∀ i, Continuous (phase i)

structure Obs (V E : Type*) [TopologicalSpace E] where
  I : Finset V
  f : (↥I → E) → ℂ
  cont : Continuous f

variable (G : Graph μ V E) (H : Obs V E)

def read (z : V → E) : ℂ := H.f (fun i => z i.val)
def mean : ℂ := ∫ ω, read H (G.X ω) ∂μ
def Y (z : V → E) : ℂ := ∑ j, G.phase j (z j)
def W (z : V → E) : ℂ := ∑ j ∈ H.I.biUnion G.N, G.phase j (z j)
def wave : ℂ := ∫ ω, Complex.exp (Y G (G.X ω)) ∂μ
def pair : ℂ := ∫ ω, read H (G.X ω) * Complex.exp (Y G (G.X ω)) ∂μ
def error (n : ℕ) : ℂ := ∫ ω, (read H (G.X ω) - mean G H) *
  LocalDeletion.remainder n (W G H (G.X ω)) * Complex.exp (Y G (G.X ω)) ∂μ

abbrev Word (j : ℕ) := Fin (j+1) → ↥(H.I.biUnion G.N)
def support {j : ℕ} (a : Word G H j) :=
  H.I ∪ univ.image (fun i => (a i).val)

def oldPos {j : ℕ} (a : Word G H j) (i : ↥H.I) : ↥(support G H a) :=
  ⟨i.val, mem_union_left _ i.property⟩
def newPos {j : ℕ} (a : Word G H j) (i : Fin (j+1)) : ↥(support G H a) :=
  ⟨(a i).val, mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩

def child {j : ℕ} (a : Word G H j) : Obs V E where
  I := support G H a
  f z := (H.f (fun i => z (oldPos G H a i)) - mean G H) *
    (- ((∏ i, -G.phase (a i).val (z (newPos G H a i))) / ((j+1).factorial : ℂ)))
  cont := by
    have hc := H.cont
    have hu := G.cont
    fun_prop

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem child_support {j : ℕ} (a : Word G H j) :
    (child G H a).I.card ≤ H.I.card + (j+1) ∧
    ∀ x ∈ (child G H a).I, x ∈ H.I ∨ ∃ i ∈ H.I, x ∈ G.N i := by
  change (support G H a).card ≤ _ ∧ ∀ x ∈ support G H a, _
  unfold support
  constructor
  · refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact card_image_le.trans (by simp)
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact Or.inl h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact Or.inr (mem_biUnion.mp (a i).property)

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem split_power (j : ℕ) (z : V → E) :
    (read H z - mean G H) * LocalDeletion.term j (W G H z) =
    ∑ a : Word G H j, read (child G H a) z := by
  have he : -W G H z = ∑ i : ↥(H.I.biUnion G.N), -G.phase i.val (z i.val) := by
    unfold W
    rw [← sum_neg_distrib]
    exact Finset.sum_subtype _ (p := fun i => i ∈ H.I.biUnion G.N) (fun _ => Iff.rfl) _
  rw [LocalDeletion.term,he,Fintype.sum_pow,Finset.sum_div,← sum_neg_distrib,mul_sum]
  rfl

omit [DecidableEq V] in
theorem compact_int (f : (V → E) → ℂ) (hf : Continuous f) :
    Integrable (fun ω => f (G.X ω)) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp G.meas).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC (G.X ω) (Set.mem_univ _))

omit [DecidableEq V] [Fintype V] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem read_cont : Continuous (read H) :=
  H.cont.comp (continuous_pi fun i => continuous_apply i.val)

omit [DecidableEq V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem Y_cont : Continuous (Y G) := by
  unfold Y
  have := G.cont
  fun_prop

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem W_cont : Continuous (W G H) := by
  unfold W
  have := G.cont
  fun_prop

omit [DecidableEq V] in
theorem pair_int : Integrable (fun ω =>
    read H (G.X ω) * Complex.exp (Y G (G.X ω))) μ :=
  compact_int G _ ((read_cont H).mul (Y_cont G).cexp)

theorem power_integral (j : ℕ) :
    (∫ ω, (read H (G.X ω) - mean G H) * LocalDeletion.term j (W G H (G.X ω)) *
        Complex.exp (Y G (G.X ω)) ∂μ) =
      ∑ a : Word G H j, pair G (child G H a) := by
  simp_rw [split_power, Finset.sum_mul]
  exact integral_finsetSum _ (fun a _ => pair_int G (child G H a))

theorem step (n : ℕ) :
    pair G H = mean G H * wave G +
    ((∑ j : Fin n, ∑ a : Word G H j.val, pair G (child G H a)) + error G H n) := by
  have hI := LocalDeletion.remove (fun i ω => G.X ω i) G.N G.sep G.refl H.I H.f
    H.cont.measurable G.phase (fun i => (G.cont i).measurable)
  have ht (j : ℕ) : Continuous (fun z => (read H z - mean G H) *
      LocalDeletion.term j (W G H z) * Complex.exp (Y G z)) := by
    have := read_cont H
    have := W_cont G H
    have := Y_cont G
    unfold LocalDeletion.term
    fun_prop
  have hr : Continuous (fun z => (read H z - mean G H) *
      LocalDeletion.remainder n (W G H z) * Complex.exp (Y G z)) := by
    have := read_cont H
    have := W_cont G H
    have := Y_cont G
    unfold LocalDeletion.remainder LocalDeletion.term
    fun_prop
  have ex := LocalDeletion.expansion (μ := μ) n (fun ω => read H (G.X ω))
    (fun ω => Y G (G.X ω)) (fun ω => W G H (G.X ω)) hI
    (compact_int G _ (read_cont H)) (compact_int G _ (Y_cont G).cexp)
    (compact_int G _ ((Y_cont G).sub (W_cont G H)).cexp) (pair_int G H)
    (fun j _ => compact_int G _ (ht j)) (compact_int G _ hr)
  change pair G H = mean G H * wave G +
    ((∑ j ∈ range n, ∫ ω, (read H (G.X ω) - mean G H) *
      LocalDeletion.term j (W G H (G.X ω)) *
      Complex.exp (Y G (G.X ω)) ∂μ) + error G H n) at ex
  simp_rw [Finset.sum_range, power_integral] at ex
  exact ex

/-- The first coordinate collects the means, the second collects every
residual, including those at internal vertices. -/
def collect (n : ℕ) (H : Obs V E) : ℂ × ℂ :=
  (mean G H, error G H n) +
  ∑ j : Fin n, ∑ a : Word G H j.val,
    collect (n - (j.val+1)) (child G H a)
termination_by n
decreasing_by omega

theorem recursive (n : ℕ) (H : Obs V E) :
    pair G H = (collect G n H).1 * wave G + (collect G n H).2 := by
  induction n using Nat.strong_induction_on generalizing H with
  | h n ih =>
    rw [step G H n,collect]
    simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sum,Prod.snd_sum,add_mul,Finset.sum_mul]
    have hsum : (∑ j : Fin n, ∑ a : Word G H j.val, pair G (child G H a)) =
        (∑ j : Fin n, ∑ a : Word G H j.val,
          (collect G (n-(j.val+1)) (child G H a)).1 * wave G) +
        (∑ j : Fin n, ∑ a : Word G H j.val,
          (collect G (n-(j.val+1)) (child G H a)).2) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      exact ih _ (by omega) _
    rw [hsum]
    ring

/-- Summing the recursion for any finite list of starting observables. -/
theorem row_expansion (n : ℕ) (H : V → Obs V E) :
    (∫ ω, (∑ i, read (H i) (G.X ω)) * Complex.exp (Y G (G.X ω)) ∂μ) =
      (∑ i, (collect G n (H i)).1) * wave G + ∑ i, (collect G n (H i)).2 := by
  simp_rw [sum_mul]
  rw [integral_finsetSum _ (fun i _ => pair_int G (H i)),← sum_add_distrib]
  exact sum_congr rfl (fun i _ => recursive G n (H i))

#print axioms child_support
#print axioms split_power
#print axioms compact_int
#print axioms read_cont
#print axioms Y_cont
#print axioms W_cont
#print axioms pair_int
#print axioms power_integral
#print axioms step
#print axioms recursive
#print axioms row_expansion
end Kernel
