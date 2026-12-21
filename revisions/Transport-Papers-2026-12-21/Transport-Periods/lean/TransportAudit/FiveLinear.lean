import TransportAudit.FiveJet

noncomputable section
namespace TransportAudit.Five

variable {c : Center} {d : ℚ} {a b : Jet} {f g : Point → ℝ}

lemma lin_bound (v : Center) (h : Point) : |lin v h| ≤ (size v : ℝ) * ‖h‖ := by
  calc
    |lin v h| ≤ ∑ i, |(v i : ℝ)*h i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |(v i : ℝ)| * ‖h‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm h i) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [size, I, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Rat.cast_add, Rat.cast_abs, add_assoc]
      rfl

lemma Valid.L_nonneg (H : Valid c d f a) : 0 ≤ a.L := by
  have := H.nonneg
  unfold Jet.L size
  positivity

lemma Valid.lip (H : Valid c d f a) (x : Point) (hx : x ∈ cube c d)
    (y : Point) (hy : y ∈ cube c d) : |f x - f y| ≤ (a.L : ℝ) * ‖x-y‖ := by
  have h := H.diff x hx y hy
  rw [Jet.L, Rat.cast_add, add_mul, add_comm]
  simpa only [sub_add_cancel] using
    (abs_add_le (f x - f y - lin a.grad (x-y)) (lin a.grad (x-y))).trans
      (add_le_add h (lin_bound _ _))

lemma Valid.near (H : Valid c d f a) (hd : 0 ≤ d)
    (x : Point) (hx : x ∈ cube c d) : |f x - (a.value : ℝ)| ≤ (a.L : ℝ) * d := by
  have hr : 0 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [← H.atCenter]
  refine (H.lip x hx (asReal c) (Metric.mem_closedBall_self hr)).trans ?_
  rw [← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (by exact_mod_cast H.L_nonneg)

lemma Valid.add (H : Valid c d f a) (K : Valid c d g b) :
    Valid c d (fun x => f x + g x) (a.add b) := by
  refine ⟨by simp [Jet.add, H.atCenter, K.atCenter], add_nonneg H.nonneg K.nonneg, ?_⟩
  intro x hx y hy
  have hl : lin (a.add b).grad (x-y) = lin a.grad (x-y) + lin b.grad (x-y) := by
    simp [Jet.add, lin, add_mul, Finset.sum_add_distrib]
  rw [hl, show (a.add b).error = a.error + b.error from rfl, Rat.cast_add, add_mul]
  rw [show f x + g x - (f y + g y) - (lin a.grad (x-y) + lin b.grad (x-y)) =
      (f x - f y - lin a.grad (x-y)) + (g x - g y - lin b.grad (x-y)) by ring]
  exact (abs_add_le _ _).trans (add_le_add (H.diff x hx y hy) (K.diff x hx y hy))

lemma Valid.neg (H : Valid c d f a) : Valid c d (fun x => -f x) a.neg := by
  refine ⟨by simp [Jet.neg, H.atCenter], H.nonneg, ?_⟩
  intro x hx y hy
  have hl : lin a.neg.grad (x-y) = -lin a.grad (x-y) := by
    simp [Jet.neg, lin, Finset.sum_neg_distrib]
  rw [hl, show -f x - -f y - -lin a.grad (x-y) = -(f x - f y - lin a.grad (x-y)) by ring,
    abs_neg]
  exact H.diff x hx y hy

end TransportAudit.Five
