import TransportAudit.RiskSample

noncomputable section
namespace TransportAudit.Risk

variable {X Θ : Type} {P : Θ → Law X} {J : Θ → ℝ} {μ : Law X} {R : ℝ}

/-- The two endpoints can be approached while retaining at least
a fraction t of every old mass. The parameter space includes all
the restrictions on admissible laws. -/
structure RangeModel (P : Θ → Law X) (J : Θ → ℝ) (μ : Law X) (R : ℝ) : Prop where
  positive : 0 < R
  bounds : ∀ i, 0 ≤ J i ∧ J i ≤ R
  approach : ∀ t : ℝ, 0<t → t<1 → ∃ i j : Θ, t*R ≤ J j - J i ∧
    (∀ x ∈ μ.sites, t*μ.wt x ≤ (P i).wt x) ∧ (∀ x ∈ μ.sites, t*μ.wt x ≤ (P j).wt x)

def attainable (P : Θ → Law X) (J : Θ → ℝ) (n : ℕ) (loss : ℝ → ℝ → ℝ) : Set ℝ :=
  {u | ∃ e : List X → ℝ, ∀ i, sample (P i) n (fun s => loss (J i) (e s)) ≤ u}

open Filter Topology

lemma lower (h : RangeModel P J μ R) (n k : ℕ) (c : ℝ)
    {loss : ℝ → ℝ → ℝ} (pos : ∀ a b, 0 ≤ loss a b)
    (pair : ∀ t : ℝ, 0 < t → ∀ a b z, t*R ≤ b-a → 2*c*t^k ≤ loss a z + loss b z)
    {u : ℝ} (hu : u ∈ attainable P J n loss) : c ≤ u := by
  obtain ⟨e,he⟩ := hu
  have hb (t : ℝ) (ht : 0 < t) (ht' : t < 1) : t^n * (2*c*t^k) ≤ 2*u := by
    obtain ⟨i,j,hgap,hi,hj⟩ := h.approach t ht ht'
    let f (s : List X) := loss (J i) (e s)
    let g (s : List X) := loss (J j) (e s)
    have h1 := (product_lower ht.le hi n (f:=f) (fun _ => pos _ _)).trans (he i)
    have h2 := (product_lower ht.le hj n (f:=g) (fun _ => pos _ _)).trans (he j)
    have hh : 2*c*t^k ≤ sample μ n f + sample μ n g := by
      rw [← add_sample,← const_sample μ n (2*c*t^k)]
      exact mono μ n fun s => pair _ ht _ _ _ hgap
    rw [two_mul u]
    exact (mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le n)).trans (by rw [mul_add]; exact add_le_add h1 h2)
  have hc : Continuous (fun t : ℝ => t^n * (2*c*t^k)) := by fun_prop
  have hd : ∀ᶠ t : ℝ in 𝓝[<] 1, t^n * (2*c*t^k) ≤ 2*u := by
    have hu' : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
    have hl := (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Iio 1))
    exact (hl.and hu').mono fun t ht => hb t ht.1 ht.2
  have ha := le_of_tendsto (hc.continuousWithinAt (x:=1) (s:=Set.Iio 1)).tendsto hd
  norm_num at ha
  linarith

lemma upper (h : RangeModel P J μ R) (n : ℕ) (c : ℝ) {loss : ℝ → ℝ → ℝ}
    (hm : ∀ a, 0 ≤ a → a ≤ R → loss a (R/2) ≤ c) :
    c ∈ attainable P J n loss := by
  refine ⟨fun _ => R/2,fun i => ?_⟩
  rw [const_sample]
  exact hm _ (h.bounds i).1 (h.bounds i).2

theorem absolute (h : RangeModel P J μ R) (n : ℕ) :
    IsLeast (attainable P J n (fun a z => |a-z|)) (R/2) := by
  refine ⟨upper h n _ (fun a ha hb => abs_le.mpr ⟨by linarith, by linarith⟩),
    fun _ hu => lower h n 1 _ (fun _ _ => abs_nonneg _) ?_ hu⟩
  intro t _ a b z hg
  linarith [neg_le_abs (a-z),le_abs_self (b-z)]

theorem squared (h : RangeModel P J μ R) (n : ℕ) :
    IsLeast (attainable P J n (fun a z => (a-z)^2)) (R^2/4) := by
  constructor
  · apply upper h n
    intro a ha hb
    nlinarith
  · intro u hu
    refine lower h n 2 _ (fun _ _ => sq_nonneg _) ?_ hu
    intro t ht a b z hg
    have hk := pow_le_pow_left₀ (mul_nonneg ht.le h.positive.le) hg 2
    nlinarith only [hk,sq_nonneg (a+b-2*z)]

end TransportAudit.Risk
