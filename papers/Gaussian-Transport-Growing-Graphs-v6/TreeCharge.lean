import LocalShell

open Finset
noncomputable section
namespace TreeCharge
variable {V A : Type*} [Fintype V] [Fintype A]

/-- A symmetric nonnegative neighborhood matrix, including vertex weights. -/
structure Budget (V : Type*) [Fintype V] where
  w : V → ℝ
  B : V → V → ℝ
  hw : ∀ i, 0 ≤ w i
  hb : ∀ i j, 0 ≤ B i j
  sym : ∀ i j, B i j = B j i
  cap : ∀ i, ∑ j, B i j * w j ≤ 1

variable (G : Budget V)

/-- Every nonnegative test of one coordinate integrates to at most
its weighted sum over the vertex set. -/
def Dominated (μ : A → ℝ) (f : A → V) : Prop :=
  ∀ g : V → ℝ, (∀ j, 0 ≤ g j) →
    ∑ a, μ a * g (f a) ≤ ∑ j, G.w j * g j

def extend (μ : A → ℝ) (f : A → V) (x : A × V) : ℝ :=
  μ x.1 * (G.B (f x.1) x.2 * G.w x.2)

theorem root : Dominated G G.w id := by
  intro _ _
  exact le_rfl

omit [Fintype A] in
theorem extend_pos (μ : A → ℝ) (f : A → V) (hμ : ∀ a, 0 ≤ μ a) :
    ∀ x, 0 ≤ extend G μ f x := by
  intro x
  exact mul_nonneg (hμ _) (mul_nonneg (G.hb _ _) (G.hw _))

theorem old (μ : A → ℝ) (f g : A → V) (hμ : ∀ a, 0 ≤ μ a)
    (hg : Dominated G μ g) :
    Dominated G (extend G μ f) (fun x => g x.1) := by
  intro t ht
  rw [Fintype.sum_prod_type]
  refine le_trans (sum_le_sum ?_) (hg t ht)
  intro a _
  simp only [extend, ← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (hμ a) (G.cap (f a))) (ht _)

theorem new (μ : A → ℝ) (f : A → V) (hf : Dominated G μ f) :
    Dominated G (extend G μ f) Prod.snd := by
  intro t ht
  rw [Fintype.sum_prod_type]
  let g := fun i => ∑ j, G.B i j * G.w j * t j
  have pos : ∀ i, 0 ≤ g i := fun i => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (G.hb _ _) (G.hw _)) (ht _)
  calc
    _ = ∑ a, μ a * g (f a) := by
      simp only [extend,g,mul_sum, mul_assoc]
    _ ≤ ∑ i, G.w i * g i := hf g pos
    _ ≤ _ := by
      simp only [g, mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      calc
        _ = (∑ i, G.B j i * G.w i) * (G.w j * t j) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i _
          rw [G.sym i j]
          ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (G.hw _) (ht _)) (G.cap j)

/-- Charge any finite list of positions, allowing repeated coordinates. -/
theorem aggregate (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (I : Finset ℕ)
    (f : ℕ → A → V) (hf : ∀ i ∈ I, Dominated G μ (f i))
    (g : V → ℝ) (hg : ∀ j, 0 ≤ g j) (cost : A → ℝ)
    (hc : ∀ a, cost a ≤ 2 * ∑ i ∈ I, g (f i a)) :
    ∑ a, μ a * cost a ≤ 2 * I.card * ∑ j, G.w j * g j := by
  calc
    _ ≤ ∑ a, μ a * (2 * ∑ i ∈ I, g (f i a)) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hc a) (hμ a)
    _ = 2 * ∑ i ∈ I, ∑ a, μ a * g (f i a) := by
      rw [sum_comm (s := I)]
      simp only [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ 2 * ∑ _i ∈ I, ∑ j, G.w j * g j :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => hf i hi g hg) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]

/-- The large-mark bound after summing over the complete argument tuple. -/
theorem large_aggregate (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (F I : Finset ℕ)
    (hi : I.Nonempty) (f : ℕ → A → V) (hf : ∀ i ∈ I, Dominated G μ (f i))
    (x : V → ℝ) (hx : ∀ j, 0 ≤ x j) (S : LocalShell.Scales) :
    (∑ a, μ a * ∑ i ∈ F with ∃ j ∈ I, 1 < S.s i * x (f j a),
      (1 / S.s i) * ∏ j ∈ I, x (f j a))
    ≤ 2 * I.card * ∑ j, G.w j * x j ^ (I.card+1) := by
  apply aggregate G μ hμ I f hf (fun j => x j ^ (I.card+1))
    (fun j => pow_nonneg (hx j) _) _
  intro a
  exact LocalShell.large S F I (fun j => x (f j a)) (fun _ => hx _) hi

/-- An arbitrary extra factor can itself be another position in the tree. -/
theorem small_aggregate (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (F I : Finset ℕ)
    (hi : I.Nonempty) (f : ℕ → A → V) (hf : ∀ i ∈ I, Dominated G μ (f i))
    (g : A → V) (hg : Dominated G μ g)
    (x : V → ℝ) (hx : ∀ j, 0 ≤ x j) (S : LocalShell.Scales) :
    (∑ a, μ a * ∑ i ∈ F with ∀ j ∈ I, S.s i * x (f j a) ≤ 1,
      S.s i * (∏ j ∈ I, x (f j a)) * x (g a))
    ≤ 2 * (I.card + 1 : ℝ) * ∑ j, G.w j * x j ^ I.card := by
  let t := fun j => x j ^ I.card
  have ht : ∀ j, 0 ≤ t j := fun j => pow_nonneg (hx j) _
  let M := ∑ j, G.w j * t j
  have h := aggregate G μ hμ I f hf t ht
    (fun a => 2 * ∑ i ∈ I, t (f i a)) (fun _ => le_rfl)
  have he := hg t ht
  calc
    _ ≤ ∑ a, μ a * (2 * ∑ i ∈ I, t (f i a)) + 2 * ∑ a, μ a * t (g a) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro a _
      refine le_trans (mul_le_mul_of_nonneg_left (LocalShell.small S F I
        (fun j => x (f j a)) (fun _ => hx _) hi (x (g a)) (hx _)) (hμ a)) ?_
      dsimp [t]
      exact le_of_eq (by ring)
    _ ≤ 2 * I.card * M + 2 * M :=
      add_le_add h (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = _ := by change _ = 2 * (I.card + 1 : ℝ) * M; ring

#print axioms root
#print axioms extend_pos
#print axioms old
#print axioms new
#print axioms aggregate
#print axioms large_aggregate
#print axioms small_aggregate
end TreeCharge
