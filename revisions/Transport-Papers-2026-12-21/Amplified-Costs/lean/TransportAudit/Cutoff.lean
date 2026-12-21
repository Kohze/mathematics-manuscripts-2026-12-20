import TransportAudit.Delayed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! From a delayed stop to a globally Lipschitz scalar witness. The derivative
of the product weight is charged once, separately from the raw derivative
increments. The operator norm is the dual norm. -/
noncomputable section
namespace TransportAudit.Cutoff
open Finset TransportAudit.Delayed
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every factor has norm at most one. -/
theorem productDerivative (f : ℕ → E → ℝ) (x : E)
    (hd : ∀ i, DifferentiableAt ℝ (f i) x) (hb : ∀ i, ‖f i x‖ ≤ 1) (n : ℕ) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ range n, f i y) x ∧
    ‖fderiv ℝ (fun y => ∏ i ∈ range n, f i y) x‖ ≤
      ∑ i ∈ range n, ‖fderiv ℝ (f i) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    let F (z : E) := ∏ i ∈ range n, f i z
    have hu : ‖F x‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i))
    have hF : DifferentiableAt ℝ F x := ih.1
    have hh := hF.hasFDerivAt.mul (hd n).hasFDerivAt
    have e : (fun y => ∏ i ∈ range (n+1), f i y) = F * f n := by
      funext y
      simp [F, prod_range_succ]
    rw [e, hh.fderiv, sum_range_succ]
    refine ⟨hh.differentiableAt, (norm_add_le _ _).trans ?_⟩
    rw [norm_smul, norm_smul, add_comm]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hb n)).trans ih.2)
      (mul_le_of_le_one_left (norm_nonneg _) hu)

abbrev Dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def cut (S : E → ℕ → Dual E) (χ : Dual E → ℝ) (k i : ℕ) (x : E) :=
  weight k χ (S x) i

def potential (D : Dual E) (S : E → ℕ → Dual E) (χ : Dual E → ℝ)
    (B : ℕ → E → ℝ) (k n : ℕ) : E → ℝ :=
  (D : E → ℝ) + ∑ i ∈ range n, cut S χ k i * B i

def budget (S : E → ℕ → Dual E) (χ : Dual E → ℝ) (B : ℕ → E → ℝ)
    (k n : ℕ) (x : E) :=
  ∑ i ∈ range n, ‖B i x‖ *
    ∑ j ∈ range (i+2-k), ‖fderiv ℝ (fun z => χ (S z j)) x‖

variable {D : Dual E} {S : E → ℕ → Dual E} {χ : Dual E → ℝ}
    {B : ℕ → E → ℝ} {k n : ℕ}

/-- The gradient of the stopped primitive differs from the stopped
sum of gradients by at most the derivative budget. -/
theorem product_error {x : E} (h0 : S x 0 = D)
    (hb : ∀ i, HasFDerivAt (B i) (S x (i+1) - S x i) x)
    (hd : ∀ i, DifferentiableAt ℝ (fun z => χ (S z i)) x)
    (hu : ∀ v, ‖χ v‖ ≤ 1) (k n : ℕ) :
    DifferentiableAt ℝ (potential D S χ B k n) x ∧
    ‖fderiv ℝ (potential D S χ B k n) x - stopped (S x) (weight k χ (S x)) n‖ ≤
      budget S χ B k n x := by
  have hc (i : ℕ) : DifferentiableAt ℝ (cut S χ k i) x ∧
      ‖fderiv ℝ (cut S χ k i) x‖ ≤ ∑ j ∈ range (i+2-k),
        ‖fderiv ℝ (fun z => χ (S z j)) x‖ :=
    productDerivative (fun i z => χ (S z i)) x hd (fun i => hu _) _
  have h := (D.hasFDerivAt (x := x)).add
    (HasFDerivAt.sum (u := range n)
      (fun i _ => (hc i).1.hasFDerivAt.mul (hb i)))
  refine ⟨h.differentiableAt, ?_⟩
  have e : fderiv ℝ (potential D S χ B k n) x - stopped (S x) (weight k χ (S x)) n =
      ∑ i ∈ range n, B i x • fderiv ℝ (cut S χ k i) x := by
    unfold potential stopped
    rw [h.fderiv, sum_add_distrib, h0]
    change D + ((∑ i ∈ range n, weight k χ (S x) i • (S x (i+1) - S x i)) + _) - _ = _
    abel
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  unfold budget
  apply sum_le_sum
  intro i _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hc i).2 (norm_nonneg _)

/-- Global Lipschitz bound, with no bound on the number of terms.
Both tolerances for the cutoff and slopes are uniform over the domain. -/
theorem global_witness {R d : ℝ} {L : ℝ≥0}
    (h0 : ∀ x, S x 0 = D) (hD : ‖D‖ ≤ R)
    (hb : ∀ x i, HasFDerivAt (B i) (S x (i+1) - S x i) x)
    (hd : ∀ x i, DifferentiableAt ℝ (fun z => χ (S z i)) x)
    (nn : ∀ v, 0 ≤ χ v) (one : ∀ v, χ v ≤ 1) (off : ∀ v, R < ‖v‖ → χ v = 0)
    (inc : ∀ x i, ‖S x (i+1) - S x i‖ ≤ d)
    (cost : ∀ x, budget S χ B k n x + (R + k*d) ≤ (L : ℝ)) :
    LipschitzWith L (potential D S χ B k n) := by
  have hv (v : Dual E) : ‖χ v‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (nn v)]
    exact one _
  have he (x : E) := product_error (h0 x) (hb x) (hd x) hv k n
  apply lipschitzWith_of_nnnorm_fderiv_le (fun x => (he x).1)
  intro x
  change ‖fderiv ℝ _ _‖ ≤ (L : ℝ)
  have dn : 0 ≤ d := (norm_nonneg _).trans (inc x 0)
  have hs := delayed_bound (S x) (by rwa [h0 x] : ‖S x 0‖ ≤ R) dn (inc x)
    nn one off k n
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (he x).2 hs).trans (cost x))

end TransportAudit.Cutoff
