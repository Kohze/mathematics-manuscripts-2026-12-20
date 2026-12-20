import UniformEstimate
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Marks (V E : Type*) [TopologicalSpace E] where
  a : V → E → ℝ
  pos : ∀ i x, 0 ≤ a i x
  cont : ∀ i, Continuous (a i)

variable (G : Graph μ V E) (A : Marks V E)
def raw (p : ℝ) (I : Finset V) (z : V → E) := ∑ i ∈ I, (A.a i (z i)) ^ p

def bill (p : ℝ) (I : Finset V) :=
  ∫ ω, raw A p I (G.X ω) ∂μ

def loadAt (p : ℝ) (I : Finset V) (z : V → E) :=
  raw A p I z + bill G A p I

def radius (p : ℝ) (I : Finset V) (z : V → E) :=
  loadAt G A p I z ^ p⁻¹

def Controlled (p : ℝ) (H : Obs V E) (k : ℕ) (C : ℝ) :=
  ∀ z, ‖read H z‖ ≤ C * radius G A p H.I z ^ k

omit [DecidableEq V] in
theorem compact_real (f : (V → E) → ℝ) (hf : Continuous f) :
    Integrable (fun ω => f (G.X ω)) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp G.meas).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC (G.X ω) (Set.mem_univ _))

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem raw_nonneg (p : ℝ) (I : Finset V) (z : V → E) :
    0 ≤ raw A p I z :=
  sum_nonneg (fun i _ => Real.rpow_nonneg (A.pos i _) _)

omit [Fintype V] [DecidableEq V] [CompactSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] in
theorem raw_cont {p : ℝ} (hp : 0 < p) (I : Finset V) : Continuous (raw A p I) := by
  unfold raw
  exact continuous_finsetSum _ fun i _ =>
    ((A.cont i).comp (continuous_apply i)).rpow_const (fun _ => Or.inr hp.le)

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem bill_pos (p : ℝ) (I : Finset V) :
    0 ≤ bill G A p I := integral_nonneg (fun _ => raw_nonneg A _ _ _)

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem load_pos (p : ℝ) (I : Finset V) (z : V → E) :
    0 ≤ loadAt G A p I z := add_nonneg (raw_nonneg A _ _ _) (bill_pos G A p I)

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem rad_pos (p : ℝ) (I : Finset V) (z : V → E) :
    0 ≤ radius G A p I z := Real.rpow_nonneg (load_pos G A _ _ _) _

omit [Fintype V] [DecidableEq V] [CompactSpace E] [BorelSpace E]
  [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem mark_le {p : ℝ} (hp : 0 < p) (I : Finset V) (z : V → E)
    {i : V} (hi : i ∈ I) : A.a i (z i) ≤ radius G A p I z := by
  have h : A.a i (z i) ^ p ≤ raw A p I z :=
    single_le_sum (f := fun j => A.a j (z j) ^ p)
      (fun j _ => Real.rpow_nonneg (A.pos j _) _) hi
  have h' := h.trans (le_add_of_nonneg_right (bill_pos G A p I))
  simpa only [radius,loadAt,Real.rpow_rpow_inv (A.pos i _) hp.ne'] using
    (Real.rpow_le_rpow (Real.rpow_nonneg (A.pos i _) p) h' (inv_nonneg.mpr hp.le))

omit [DecidableEq V] in
theorem rad_mono {p : ℝ} (hp : 0 < p) {I J : Finset V} (h : I ⊆ J) (z : V → E) :
    radius G A p I z ≤ radius G A p J z := by
  have hraw : ∀ x, raw A p I x ≤ raw A p J x := fun x =>
    sum_le_sum_of_subset_of_nonneg h (fun i _ _ => Real.rpow_nonneg (A.pos i _) _)
  have he : bill G A p I ≤ bill G A p J :=
    integral_mono (compact_real G _ (raw_cont A hp I)) (compact_real G _ (raw_cont A hp J))
      (fun ω => hraw (G.X ω))
  exact Real.rpow_le_rpow (load_pos G A p I z) (add_le_add (hraw z) he)
    (inv_nonneg.mpr hp.le)

omit [DecidableEq V] in
theorem centering {p C : ℝ} {k : ℕ} (H : Obs V E)
    (hp : 0 < p) (hk : (k : ℝ) ≤ p) (hc : 0 ≤ C) (h : Controlled G A p H k C)
    (z : V → E) :
    ‖read H z - mean G H‖ ≤ 3 * C * radius G A p H.I z ^ k := by
  let t := p⁻¹ * (k:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : t ≤ 1 := by
    unfold t
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact hk
  let Q := loadAt G A p H.I
  have Qc : Continuous Q := (raw_cont A hp H.I).add continuous_const
  have pc : Continuous (fun x : ℝ => x ^ t) :=
    continuous_id.rpow_const (fun _ => Or.inr ht)
  have rid (x : V → E) : radius G A p H.I x ^ k = Q x ^ t :=
    (Real.rpow_mul_natCast (load_pos G A p H.I x) p⁻¹ k).symm
  have hj : (∫ ω, Q (G.X ω) ^ t ∂μ) ≤ (∫ ω, Q (G.X ω) ∂μ) ^ t :=
    (Real.concaveOn_rpow ht h1).le_map_integral pc.continuousOn isClosed_Ici
      (ae_of_all _ (fun ω => load_pos G A _ _ _)) (compact_real G _ Qc)
      (compact_real G _ (pc.comp Qc))
  have hi : (∫ ω, Q (G.X ω) ∂μ) ≤ 2 * Q z := by
    unfold Q loadAt
    rw [integral_add (compact_real G _ (raw_cont A hp H.I)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    unfold bill
    linarith [raw_nonneg A p H.I z]
  have hmean : ‖mean G H‖ ≤ C * (2 * Q z ^ t) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hcomp := compact_real G _ (pc.comp Qc)
    calc
      _ ≤ ∫ ω, C * Q (G.X ω) ^ t ∂μ := by
        apply integral_mono (compact_int G _ (read_cont H)).norm (hcomp.const_mul C)
        intro ω
        change ‖read H (G.X ω)‖ ≤ C * Q (G.X ω) ^ t
        rw [← rid]
        exact h _
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hc
        refine hj.trans ((Real.rpow_le_rpow (integral_nonneg (fun ω =>
          load_pos G A p H.I (G.X ω))) hi ht).trans ?_)
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (load_pos G A p H.I z)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) h1)
          (Real.rpow_nonneg (load_pos G A _ _ _) _)
  refine (norm_sub_le_of_le (h z) hmean).trans ?_
  rw [rid]
  exact le_of_eq (by ring)

theorem prod_ceiling {α : Type*} (I : Finset α) (f : α → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ b) :
    ∏ i ∈ I, f i ≤ b ^ I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact mul_le_mul (h i) ih (prod_nonneg fun j _ => h0 j) hb

theorem child_control {p C L : ℝ} {k j : ℕ} (H : Obs V E)
    (hp : 0 < p) (hk : (k : ℝ) ≤ p) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ L * A.a i e)
    (h : Controlled G A p H k C) (a : Word G H j) :
    Controlled G A p (child G H a) (k+(j+1)) (3*C*L^(j+1)) := by
  intro z
  let R := radius G A p (support G H a) z
  have hr : 0 ≤ R := rad_pos G A p _ z
  have hsub : H.I ⊆ support G H a := subset_union_left
  have old : ‖read H z - mean G H‖ ≤ 3 * C * R^k :=
    (centering G A H hp hk hc h z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (rad_pos G A p _ z) (rad_mono G A hp hsub z) k) (by positivity))
  let f := fun i => -G.phase (a i).val (z (a i).val)
  have he : ∀ i, ‖f i‖ ≤ L * R := by
    intro i
    rw [show f i = -G.phase (a i).val (z (a i).val) from rfl,norm_neg]
    exact (phase _ _).trans (mul_le_mul_of_nonneg_left
      (mark_le G A hp _ z (newPos G H a i).property) hl)
  have hw : ‖-((∏ i, f i) / ((j+1).factorial : ℂ))‖ ≤ (L*R)^(j+1) := by
    rw [norm_neg,norm_div,norm_prod,Complex.norm_natCast]
    refine le_trans (div_le_self (prod_nonneg fun i _ => norm_nonneg _)
      (Nat.one_le_cast.mpr (Nat.factorial_pos (j+1)))) ?_
    simpa using prod_ceiling univ (fun i => ‖f i‖) (L*R) (by positivity)
      (fun i => norm_nonneg _) he
  change ‖(read H z - mean G H) * (- ((∏ i, f i) / ((j+1).factorial : ℂ)))‖ ≤
    3 * C * L ^ (j+1) * R ^ (k+(j+1))
  rw [norm_mul]
  refine (mul_le_mul old hw (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by rw [mul_pow,pow_add]; ring)

#print axioms compact_real
#print axioms raw_nonneg
#print axioms raw_cont
#print axioms bill_pos
#print axioms load_pos
#print axioms rad_pos
#print axioms mark_le
#print axioms rad_mono
#print axioms centering
#print axioms prod_ceiling
#print axioms child_control
end Kernel
