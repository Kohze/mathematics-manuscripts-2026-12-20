import TransportAudit.FiveLinear

noncomputable section
namespace TransportAudit.Five

variable {c : Center} {d : ℚ} {a b : Jet} {f g : Point → ℝ}

lemma lin_mul (a b : Jet) (d : ℚ) (z : Point) :
    lin (Jet.mul d a b).grad z =
    (a.value : ℝ) * lin b.grad z + (b.value : ℝ) * lin a.grad z := by
  simp [lin, Jet.mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma Valid.mul (hd : 0 ≤ d) (H : Valid c d f a) (K : Valid c d g b) :
    Valid c d (fun x => f x * g x) (Jet.mul d a b) := by
  have ha := H.L_nonneg
  have hb := K.L_nonneg
  have ha' := H.nonneg
  have hb' := K.nonneg
  refine ⟨by simp [Jet.mul, H.atCenter, K.atCenter], by dsimp [Jet.mul]; positivity, ?_⟩
  intro x hx y hy
  rw [lin_mul]
  let A := (a.value : ℝ)
  let B := (b.value : ℝ)
  let h := x-y
  have emb : 0 ≤ (a.L : ℝ) * d := by positivity
  have emc : 0 ≤ (b.L : ℝ) * d := by positivity
  calc
    _ = |A * (g x - g y - lin b.grad h) + B * (f x - f y - lin a.grad h) +
        (f x - A) * (g x - g y) + (g y - B) * (f x - f y)| := by
          unfold A B h
          congr 1
          ring
    _ ≤ |A| * ((b.error : ℝ) * ‖h‖) + |B| * ((a.error : ℝ) * ‖h‖) +
        ((a.L : ℝ) * d) * ((b.L : ℝ) * ‖h‖) + ((b.L : ℝ) * d) * ((a.L : ℝ) * ‖h‖) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (K.diff x hx y hy) (abs_nonneg _)
              · rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (H.diff x hx y hy) (abs_nonneg _)
            · rw [abs_mul]
              exact mul_le_mul (H.near hd x hx) (K.lip x hx y hy) (abs_nonneg _) emb
          · rw [abs_mul]
            exact mul_le_mul (K.near hd y hy) (H.lip x hx y hy) (abs_nonneg _) emc
    _ = _ := by
          unfold A B h
          simp only [Jet.mul, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, Rat.cast_ofNat]
          ring

theorem form_valid (hd : 0 ≤ d) (e : Form) :
    Valid c d (fun x => e.eval x) (e.jet c d) := by
  induction e with
  | scalar q =>
    refine ⟨rfl, le_refl _, ?_⟩
    intro x hx y hy
    simp [Form.jet, lin]
  | coord i =>
    refine ⟨rfl, le_refl _, ?_⟩
    intro x hx y hy
    simp [Form.jet, lin, apply_ite (Rat.cast (K := ℝ)), ite_mul]
  | add _ _ h k => exact h.add k
  | neg _ h => exact h.neg
  | mul _ _ h k => exact Valid.mul hd h k

end TransportAudit.Five
