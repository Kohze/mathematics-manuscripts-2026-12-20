import SupportMoments
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)

def expected (p : ℝ) (i : V) := ∫ ω, A.a i (G.X ω i) ^ p ∂μ

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem expected_pos (p : ℝ) (i : V) :
    0 ≤ expected G A p i := integral_nonneg fun _ => Real.rpow_nonneg (A.pos _ _) _

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem power_cont {p : ℝ} (hp : 0 < p) (i : V) :
    Continuous (fun z : V → E => A.a i (z i) ^ p) :=
  ((A.cont i).comp (continuous_apply i)).rpow_const (fun _ => Or.inr hp.le)

omit [DecidableEq V] in
theorem bill_eq {p : ℝ} (hp : 0 < p) (I : Finset V) :
    bill G A p I = ∑ i ∈ I, expected G A p i := by
  exact integral_finsetSum I (fun i _ => compact_real G _ (power_cont A hp i))

/-- The spatial weight has a continuous majorant independent of vertex i.
The same numerical bound L is used for its mean and all majorant means. -/
structure Shield (w : (V → E) → ℝ) (L : ℝ) : Prop where
  cont : Continuous w
  pos : ∀ z, 0 ≤ w z
  mean : (∫ ω, w (G.X ω) ∂μ) ≤ L
  away : ∀ i, ∃ b : (↥(univ \ G.N i) → E) → ℝ, Continuous b ∧
    (∀ z : V → E, w z ≤ b (fun j => z j.val)) ∧
    (∫ ω, b (fun j => G.X ω j.val) ∂μ) ≤ L

theorem weighted_vertex {p L : ℝ} (hp : 0 < p)
    {w : (V → E) → ℝ} (hw : Shield G w L) (i : V) :
    (∫ ω, A.a i (G.X ω i) ^ p * w (G.X ω) ∂μ) ≤ expected G A p i * L := by
  obtain ⟨b,hb,hdom,hl⟩ := hw.away i
  let J := univ \ G.N i
  have far : ∀ j ∈ ({i}:Finset V), ∀ k ∈ J, k ∉ G.N j := by
    intro j hj k hk
    rw [mem_singleton.mp hj]
    exact (mem_sdiff.mp hk).2
  have dis : Disjoint ({i}:Finset V) J := by
    rw [disjoint_left]
    intro j hj hj'
    exact far j hj j hj' (G.refl j)
  let a := fun x : ↥({i}:Finset V) → E => A.a i (x ⟨i,mem_singleton_self _⟩) ^ p
  have ca : Continuous a :=
    ((A.cont i).comp (continuous_apply _)).rpow_const (fun _ => Or.inr hp.le)
  let B := fun z : V → E => b (fun j => z j.val)
  have cb : Continuous B := hb.comp (continuous_pi fun j => continuous_apply j.val)
  have hi : IndepFun (fun ω => A.a i (G.X ω i) ^ p) (fun ω => B (G.X ω)) μ :=
    (G.sep _ J dis far).comp ca.measurable hb.measurable
  calc
    _ ≤ ∫ ω, A.a i (G.X ω i) ^ p * B (G.X ω) ∂μ := by
      exact integral_mono (compact_real G _ ((power_cont A hp i).mul hw.cont))
        (compact_real G _ ((power_cont A hp i).mul cb))
        (fun ω => mul_le_mul_of_nonneg_left (hdom _) (Real.rpow_nonneg (A.pos _ _) _))
    _ = expected G A p i * (∫ ω, B (G.X ω) ∂μ) :=
      hi.integral_fun_mul_eq_mul_integral (compact_real G _ (power_cont A hp i)).1
        (compact_real G _ cb).1
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (expected_pos G A p i)

theorem weighted_raw {p L : ℝ} (hp : 0 < p)
    {w : (V → E) → ℝ} (hw : Shield G w L) (I : Finset V) :
    (∫ ω, raw A p I (G.X ω) * w (G.X ω) ∂μ) ≤ bill G A p I * L := by
  simp_rw [raw,sum_mul]
  rw [integral_finsetSum I (f := fun i ω => A.a i (G.X ω i) ^ p * w (G.X ω)) (fun i _ => compact_real G _ ((power_cont A hp i).mul hw.cont)),
    bill_eq G A hp, sum_mul]
  exact sum_le_sum (fun i _ => weighted_vertex G A hp hw i)

theorem weighted_load {p L : ℝ} (hp : 0 < p)
    {w : (V → E) → ℝ} (hw : Shield G w L) (I : Finset V) :
    (∫ ω, loadAt G A p I (G.X ω) * w (G.X ω) ∂μ) ≤ 2 * bill G A p I * L := by
  simp_rw [loadAt,add_mul]
  rw [integral_add (f := fun ω => raw A p I (G.X ω) * w (G.X ω)) (compact_real G _ ((raw_cont A hp I).mul hw.cont))
    ((compact_real G _ hw.cont).const_mul _), integral_const_mul]
  refine (add_le_add (weighted_raw G A hp hw I)
    (mul_le_mul_of_nonneg_left hw.mean (bill_pos G A p I))).trans ?_
  exact le_of_eq (by ring)

/-- Polynomial spatial weights, with an explicit constant from deleting N[i]. -/
theorem polynomial_shield {F : Type*} [NormedAddCommGroup F] (X : V → E → F)
    (hx : ∀ i, Continuous (X i)) (M : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (cap : ∀ i (z : V → E), ‖∑ j ∈ G.N i, X j (z j)‖ ≤ b) :
    let w := fun z : V → E => (1 + ‖∑ i, X i (z i)‖)^M
    Shield G w ((1+2*b)^M * ∫ ω, w (G.X ω) ∂μ) := by
  let T := fun z : V → E => ∑ i, X i (z i)
  let w := fun z => (1 + ‖T z‖)^M
  have hc : Continuous w := by unfold w T; fun_prop
  have hw : ∀ z, 0 ≤ w z := fun z => by unfold w; positivity
  refine ⟨hc,hw,?_,?_⟩
  · exact le_mul_of_one_le_left (integral_nonneg (fun _ => hw _))
      (one_le_pow₀ (by linarith))
  intro i
  let J := univ \ G.N i
  let B := fun z : ↥J → E => (1 + b + ‖∑ j : ↥J, X j.val (z j)‖)^M
  have hB : Continuous B := by unfold B; fun_prop
  let R := fun z : V → E => B (fun j => z j.val)
  have hcR : Continuous R := hB.comp (continuous_pi fun j => continuous_apply j.val)
  have key (z : V → E) : w z ≤ R z ∧ R z ≤ (1+2*b)^M * w z := by
    let W := ∑ j ∈ G.N i, X j (z j)
    have hW : ‖W‖ ≤ b := cap i z
    have eq : R z = (1+b+‖T z - W‖)^M := by
      unfold R B
      rw [← sum_subtype J (p := fun j => j ∈ J) (fun _ => Iff.rfl) (fun j => X j (z j))]
      unfold J
      rw [sum_sdiff_eq_sub (subset_univ _)]
    rw [eq]
    unfold w
    constructor
    · apply pow_le_pow_left₀ (by positivity)
      have := norm_le_norm_add_norm_sub W (T z)
      rw [norm_sub_rev] at this
      linarith
    · rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [norm_sub_le (T z) W, mul_nonneg hb (norm_nonneg (T z))]
  refine ⟨B,hB,fun z => (key z).1,?_⟩
  rw [← integral_const_mul]
  exact integral_mono (compact_real G _ hcR) ((compact_real G _ hc).const_mul _)
    (fun ω => (key (G.X ω)).2)

#print axioms expected_pos
#print axioms power_cont
#print axioms bill_eq
#print axioms weighted_vertex
#print axioms weighted_raw
#print axioms weighted_load
#print axioms polynomial_shield
end Kernel
