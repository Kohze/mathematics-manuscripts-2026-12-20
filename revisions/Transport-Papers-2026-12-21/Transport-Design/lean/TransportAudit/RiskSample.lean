import TransportAudit.GridMass

noncomputable section
namespace TransportAudit.Risk

structure Law (X : Type) where
  sites : Finset X
  wt : X → ℝ
  pos : ∀ i, 0 ≤ wt i
  off : ∀ i, i ∉ sites → wt i = 0
  total : ∑ i ∈ sites, wt i = 1

variable {X : Type}

/-- Expectation under n independent draws in list order.
We use total functions on lists, evaluated only on lists of length n. -/
def sample (μ : Law X) : ℕ → (List X → ℝ) → ℝ
| 0, f => f []
| n+1, f => ∑ i ∈ μ.sites, μ.wt i * sample μ n (fun s => f (i::s))

lemma const_sample (μ : Law X) (n : ℕ) (c : ℝ) :
    sample μ n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sample,ih,← Finset.sum_mul,μ.total,one_mul]

lemma add_sample (μ : Law X) (n : ℕ) (f g : List X → ℝ) :
    sample μ n (fun s => f s+g s) = sample μ n f + sample μ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sample]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_add,← ih]

lemma mono (μ : Law X) (n : ℕ) {f g : List X → ℝ} (h : ∀ s, f s ≤ g s) :
    sample μ n f ≤ sample μ n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [sample]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (ih (fun s => h (i::s))) (μ.pos i)

lemma nonneg (μ : Law X) (n : ℕ) {f : List X → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ sample μ n f := (const_sample μ n 0).symm.le.trans (mono μ n h)

lemma product_lower {μ ν : Law X} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ μ.sites, t*μ.wt i ≤ ν.wt i)
    (n : ℕ) {f : List X → ℝ} (hf : ∀ s, 0 ≤ f s) :
    t^n * sample μ n f ≤ sample ν n f := by
  classical
  induction n generalizing f with
  | zero => simp [sample]
  | succ n ih =>
    simp only [sample,Finset.mul_sum]
    let g (i : X) := ν.wt i * sample ν n (fun s => f (i::s))
    have hg (i : X) : 0 ≤ g i := mul_nonneg (ν.pos i) (nonneg ν n fun s => hf (i::s))
    refine le_trans (b:=∑ i ∈ μ.sites, g i) ?_ ?_
    · apply Finset.sum_le_sum
      intro i hi
      have hh := mul_le_mul (h i hi) (ih (f:=fun s => f (i::s)) (fun s => hf _))
        (mul_nonneg (pow_nonneg ht n) (nonneg μ n (fun s => hf (i::s)))) (ν.pos i)
      unfold g
      rw [pow_succ]
      linarith only [hh]
    · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_union_left (s₂:=ν.sites)) (fun i _ _ => hg i)) ?_
      apply le_of_eq
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro i _ hi
      rw [ν.off i hi,zero_mul]

end TransportAudit.Risk
