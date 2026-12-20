import EndpointGate
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)

variable (p : ℕ)

def localRadius (I : Finset V) (x : ↥I → E) :=
  ((∑ i : ↥I, A.a i.val (x i)^p) + bill G A p I) ^ ((p:ℝ)⁻¹)

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem local_cont (I : Finset V) : Continuous (localRadius G A p I) := by
  have := A.cont
  unfold localRadius
  apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
  fun_prop

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem local_eq (I : Finset V) (z : V → E) :
    localRadius G A p I (fun i => z i.val) = radius G A p I z := by
  unfold localRadius radius loadAt raw
  simp_rw [Real.rpow_natCast]
  rw [← sum_subtype I (p := fun j => j ∈ I) (fun _ => Iff.rfl) (fun i => A.a i (z i)^p)]

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem radius_cont (I : Finset V) : Continuous (radius G A p I) := by
  simp_rw [show radius G A p I = fun z => localRadius G A p I (fun i => z i.val) from
    funext (fun z => (local_eq G A p I z).symm)]
  exact (local_cont G A p I).comp (continuous_pi fun i => continuous_apply i.val)

def lastWord (s : ℝ) (H : Obs V E) {n : ℕ} (a : Word G H n) : Obs V E where
  I := support G H a
  f z := (gate (s * localRadius G A p H.I (fun i => z (oldPos G H a i))) : ℂ) *
    (child G H a).f z
  cont := by
    have := gate_cont
    have := local_cont G A p H.I
    have := (child G H a).cont
    fun_prop

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem last_read (s : ℝ) (H : Obs V E) {n : ℕ} (a : Word G H n) (z : V → E) :
    read (lastWord G A p s H a) z =
      (gate (s * radius G A p H.I z) : ℂ) * read (child G H a) z := by
  rw [← local_eq]
  rfl

def blend (s : ℝ) (H : Obs V E) (n : ℕ) (z : V → E) :=
  let g : ℂ := gate (s * radius G A p H.I z)
  (read H z - mean G H) * ((1-g)*LocalDeletion.remainder n (W G H z) +
    g * LocalDeletion.remainder (n+1) (W G H z)) * Complex.exp (Y G z)

theorem extraction (s : ℝ) (H : Obs V E) (n : ℕ) :
    error G H n = (∫ ω, blend G A p s H n (G.X ω) ∂μ) +
      (∑ a : Word G H n, mean G (lastWord G A p s H a)) * wave G +
      ∑ a : Word G H n, error G (lastWord G A p s H a) 0 := by
  have hb : Continuous (blend G A p s H n) := by
    have := gate_cont
    have := radius_cont G A p H.I
    have := read_cont H
    have := W_cont G H
    have := Y_cont G
    unfold blend LocalDeletion.remainder LocalDeletion.term
    fun_prop
  have he (z : V → E) : (read H z - mean G H) * LocalDeletion.remainder n (W G H z) *
      Complex.exp (Y G z) = blend G A p s H n z +
        ∑ a : Word G H n, read (lastWord G A p s H a) z * Complex.exp (Y G z) := by
    simp_rw [last_read]
    rw [← sum_mul,← mul_sum,← split_power]
    unfold blend
    rw [LocalDeletion.next_term n]
    ring
  have hp (a : Word G H n) : pair G (lastWord G A p s H a) =
      mean G (lastWord G A p s H a) * wave G + error G (lastWord G A p s H a) 0 := by
    simpa using step G (lastWord G A p s H a) 0
  have hint := fun (a : Word G H n) (_ : a ∈ univ) => pair_int G (lastWord G A p s H a)
  unfold error
  simp_rw [he]
  rw [integral_add (compact_int G _ hb) (integrable_finsetSum _ hint),integral_finsetSum _ hint]
  change _ + (∑ a : Word G H n, pair G (lastWord G A p s H a)) = _
  simp_rw [hp]
  rw [sum_add_distrib,← sum_mul,add_assoc]
  rfl

#print axioms local_cont
#print axioms local_eq
#print axioms radius_cont
#print axioms last_read
#print axioms extraction
end Kernel
