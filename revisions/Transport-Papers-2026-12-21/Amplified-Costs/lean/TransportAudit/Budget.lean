import TransportAudit.Cutoff
import TransportAudit.Lag

/-! Charge each derivative term to its lag, retaining the exact end indices.
The single theorem uniform_witness combines this counting argument with
the norm and derivative bounds for the delayed test. -/
noncomputable section
namespace TransportAudit.Budget
open Filter Finset TransportAudit.Lag TransportAudit.Cutoff
open scoped NNReal

abbrev Idx := Σ _ : ℕ, Σ _ : ℕ, ℕ

def input (k n : ℕ) : Finset Idx :=
  (range n).sigma fun i => (range (i+2-k)).sigma fun l => range l

def output (k n : ℕ) : Finset Idx :=
  (range n).sigma fun r => (range n).sigma fun _ => range (r+k+1)

def encode (k : ℕ) (u : Idx) : Idx :=
  ⟨u.1-u.2.2-k,u.2.2,u.2.1-u.2.2-1⟩

lemma inject (k n : ℕ) : Set.InjOn (encode k) (input k n) := by
  rintro ⟨i,l,j⟩ hi ⟨i',l',j'⟩ hi' he
  simp [input] at hi hi'
  simp [encode] at he
  obtain ⟨rfl,rfl,rfl⟩ : i = i' ∧ l = l' ∧ j = j' := by omega
  rfl

lemma lands (k n : ℕ) : image (encode k) (input k n) ⊆ output k n := by
  intro u hu
  obtain ⟨⟨i,l,j⟩,hi,rfl⟩ := mem_image.mp hu
  simp [input, mem_sigma] at hi
  simp [output, encode, mem_sigma]
  omega

def charge (b d : ℕ → ℝ) (k n : ℕ) :=
  ∑ i ∈ range n, b i * ∑ l ∈ range (i+2-k), ∑ j ∈ range l, d j

/-- b controls the primitive. d controls the contribution of one step
to the derivative of a later prefix cutoff. -/
theorem charge_bound {b d c : ℕ → ℝ} {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hc : ∀ i, 0 ≤ c i) (k n : ℕ)
    (h : ∀ i < n, ∀ j, j+k ≤ i → b i * d j ≤ M * a^(i-j) * (c j * c i)) :
    charge b d k n ≤ M * lagSum (geometricKernel a) c k n := by
  let f (z : Idx) := b z.1 * d z.2.2
  let g (z : Idx) := M * a^(z.1+k) * (c z.2.1 * c (z.1+k+z.2.1))
  have hs : ∑ z ∈ input k n, f z ≤ ∑ z ∈ output k n, g z := by
    refine sum_le_sum_of_injOn (encode k) (inject k n) (lands k n) ?_ ?_
    · rintro ⟨i,l,j⟩ hi
      simp [input, mem_sigma] at hi
      simp only [f,g,encode]
      rw [show i-j-k+k = i-j by omega, show i-j+j = i by omega]
      exact h i hi.1 j (by omega)
    · intro z _ _
      unfold g
      exact mul_nonneg (mul_nonneg hM (pow_nonneg ha _)) (mul_nonneg (hc _) (hc _))
  have hin : ∑ z ∈ input k n, f z = charge b d k n := by
    simp only [input, sum_sigma, f, charge, mul_sum]
  have hout : ∑ z ∈ output k n, g z = M * lagSum (geometricKernel a) c k n := by
    simp only [output, sum_sigma, g, sum_const, card_range, nsmul_eq_mul, lagSum,
      geometricKernel, mul_sum, Nat.cast_add, Nat.cast_one]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rwa [hin, hout] at hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every large enough lag k, independently of the row length,
the Lipschitz allowance is the stopping radius plus k increments
plus any prescribed positive tolerance. -/
theorem uniform_witness {a M ε : ℝ} (ha : 0 ≤ a) (hlt : a < 1)
    (hm : 0 < M) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (n : ℕ) (D : Dual E) (S : E → ℕ → Dual E) (χ : Dual E → ℝ)
      (B : ℕ → E → ℝ) (R δ : ℝ) (L : ℝ≥0) (c d : ℕ → ℝ),
      (∀ i, 0 ≤ c i) → (∀ m, ∑ i ∈ range m, (c i)^2 ≤ 1) →
      (∀ x, S x 0 = D) → ‖D‖ ≤ R →
      (∀ x i, HasFDerivAt (B i) (S x (i+1) - S x i) x) →
      (∀ x i, DifferentiableAt ℝ (fun z => χ (S z i)) x) →
      (∀ v, 0 ≤ χ v) → (∀ v, χ v ≤ 1) → (∀ v, R < ‖v‖ → χ v = 0) →
      (∀ x i, ‖S x (i+1) - S x i‖ ≤ δ) →
      (∀ x l, ‖fderiv ℝ (fun z => χ (S z l)) x‖ ≤ ∑ j ∈ range l, d j) →
      (∀ x, ∀ i < n, ∀ j, j+k ≤ i → ‖B i x‖ * d j ≤ M * a^(i-j) * (c j * c i)) →
      R + k*δ + ε ≤ (L : ℝ) → LipschitzWith L (potential D S χ B k n) := by
  filter_upwards [uniform_tail ha hlt (div_pos he hm)] with k hk
  intro n D S χ B R δ L c d hpos hsq h0 hD hb hd nn one off inc deriv cost Lbig
  apply global_witness h0 hD hb hd nn one off inc
  intro x
  have hh : budget S χ B k n x ≤ charge (fun i => ‖B i x‖) d k n := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun l _ => deriv x l)) (norm_nonneg _)
  have hc := hh.trans (charge_bound ha hm.le hpos k n (cost x))
  have ht := (lt_div_iff₀ hm).mp (hk c hsq n)
  linarith

end TransportAudit.Budget
