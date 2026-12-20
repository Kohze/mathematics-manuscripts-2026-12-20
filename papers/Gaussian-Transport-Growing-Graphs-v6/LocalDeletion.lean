import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace LocalDeletion
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The deletion identity for complex-valued test functions on any probability space. -/
theorem deletion (H F Z : Ω → ℂ) (ind : IndepFun H Z μ)
    (hH : Integrable H μ) (hF : Integrable F μ) (hZ : Integrable Z μ)
    (hHF : Integrable (fun ω => H ω * F ω) μ) :
    (∫ ω, H ω * F ω ∂μ) =
      (∫ ω, H ω ∂μ) * (∫ ω, F ω ∂μ) +
      ∫ ω, (H ω - (∫ x, H x ∂μ)) * (F ω - Z ω) ∂μ := by
  let c := ∫ x, H x ∂μ
  have hHZ : Integrable (fun ω => H ω * Z ω) μ := ind.integrable_mul hH hZ
  have hD : Integrable (fun ω => H ω * (F ω - Z ω)) μ := by
    simp_rw [mul_sub]
    exact hHF.sub hHZ
  have hfz : Integrable (fun ω => F ω - Z ω) μ := hF.sub hZ
  simp_rw [sub_mul]
  rw [integral_sub hD (hfz.const_mul c), integral_const_mul, integral_sub hF hZ]
  simp_rw [mul_sub]
  rw [integral_sub hHF hHZ, ind.integral_fun_mul_eq_mul_integral hH.1 hZ.1]
  ring

def term (j : ℕ) (w : ℂ) : ℂ := - ((-w)^(j+1) / (Nat.factorial (j+1) : ℂ))

def remainder (n : ℕ) (w : ℂ) : ℂ :=
  1 - Complex.exp (-w) - ∑ j ∈ range n, term j w

theorem next_term (n : ℕ) (w : ℂ) :
    remainder n w = term n w + remainder (n+1) w := by
  unfold remainder
  rw [sum_range_succ]
  ring

theorem split (n : ℕ) (h y w : ℂ) :
    h * (Complex.exp y - Complex.exp (y-w)) =
    (∑ j ∈ range n, h * term j w * Complex.exp y) +
    h * remainder n w * Complex.exp y := by
  rw [sub_eq_add_neg y w,Complex.exp_add, ← sum_mul, ← mul_sum]
  unfold remainder
  ring

/-- One step at arbitrary order, with the exact residual retained. The local
phase W and total phase Y may be dependent. -/
theorem expansion (n : ℕ) (H Y W : Ω → ℂ)
    (ind : IndepFun H (fun ω => Y ω - W ω) μ)
    (hH : Integrable H μ) (hF : Integrable (fun ω => Complex.exp (Y ω)) μ)
    (hZ : Integrable (fun ω => Complex.exp (Y ω - W ω)) μ)
    (hHF : Integrable (fun ω => H ω * Complex.exp (Y ω)) μ)
    (hT : ∀ j ∈ range n, Integrable (fun ω =>
      (H ω - ∫ x, H x ∂μ) * term j (W ω) * Complex.exp (Y ω)) μ)
    (hR : Integrable (fun ω =>
      (H ω - ∫ x, H x ∂μ) * remainder n (W ω) * Complex.exp (Y ω)) μ) :
    (∫ ω, H ω * Complex.exp (Y ω) ∂μ) =
      (∫ ω, H ω ∂μ) * (∫ ω, Complex.exp (Y ω) ∂μ) +
      ((∑ j ∈ range n, ∫ ω,
        (H ω - ∫ x, H x ∂μ) * term j (W ω) * Complex.exp (Y ω) ∂μ) +
      ∫ ω, (H ω - ∫ x, H x ∂μ) * remainder n (W ω) * Complex.exp (Y ω) ∂μ) := by
  have hz : IndepFun H (fun ω => Complex.exp (Y ω - W ω)) μ :=
    ind.comp measurable_id Complex.continuous_exp.measurable
  rw [deletion _ _ _ hz hH hF hZ hHF]
  congr 1
  simp_rw [split n]
  rw [integral_add (integrable_finsetSum _ hT) hR, integral_finsetSum _ hT]

variable {V E : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace E]

/-- Joint separation of disjoint families, with closed neighborhoods N. -/
def Separated (μ : Measure Ω) (X : V → Ω → E) (N : V → Finset V) : Prop :=
  ∀ I J : Finset V, Disjoint I J → (∀ i ∈ I, ∀ j ∈ J, j ∉ N i) →
    IndepFun (fun ω (i : ↥I) => X i.val ω) (fun ω (j : ↥J) => X j.val ω) μ

/-- Independence after deleting the union of closed neighborhoods.
The observable H may contain repeated and individually cut factors. -/
theorem remove (X : V → Ω → E) (N : V → Finset V) (hs : Separated μ X N)
    (hrefl : ∀ i, i ∈ N i) (I : Finset V)
    (H : (↥I → E) → ℂ) (hH : Measurable H)
    (u : V → E → ℂ) (hu : ∀ j, Measurable (u j)) :
    IndepFun (fun ω => H (fun i => X i.val ω))
      (fun ω => (∑ j, u j (X j ω)) - ∑ j ∈ I.biUnion N, u j (X j ω)) μ := by
  let J := univ \ I.biUnion N
  have far : ∀ i ∈ I, ∀ j ∈ J, j ∉ N i := by
    intro i hi j hj h
    exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,hi,h⟩)
  have dis : Disjoint I J := by
    rw [disjoint_left]
    intro i hi hj
    exact far i hi i hj (hrefl i)
  let g : (↥J → E) → ℂ := fun z => ∑ j : ↥J, u j.val (z j)
  have hg : Measurable g :=
    Finset.measurable_fun_sum _ (fun j _ => (hu j.val).comp (measurable_pi_apply j))
  have eq : (fun ω => (∑ j, u j (X j ω)) - ∑ j ∈ I.biUnion N, u j (X j ω)) =
      (fun ω => g (fun j => X j.val ω)) := by
    funext ω
    rw [← sum_sdiff_eq_sub (subset_univ (I.biUnion N))]
    exact Finset.sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => u j (X j ω))
  rw [eq]
  exact (hs I J dis far).comp hH hg

#print axioms deletion
#print axioms next_term
#print axioms split
#print axioms expansion
#print axioms remove
end LocalDeletion
