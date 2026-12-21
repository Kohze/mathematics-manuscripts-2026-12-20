import TransportAudit.Ordered

/-! A lower bound for all conditional competitors, followed by two infimum estimates. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory TransportAudit.Arrays

private lemma conditional_bound {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (x : ℝ) (u : ℝ → ℝ) (hi : Integrable u γ) (hu : Integrable (fun y => u y ^ 4) γ)
    (hm : Integrable (fun y => u y ^ 2 * y^2) γ) (he : (∫ y, u y ∂γ) = x) :
    r*x^4 + 2*s*x^2 - 8*s^2/(3*r) ≤
      ∫ y, r*u y^4 + 2*s*(u y^2*y^2) ∂γ := by
  let c := 4*s^2/(3*r)
  let d := 4*r*x^3 + 4*s*x
  let f := fun y => (r*x^4 - c) + (2*s*x^2+2*c)*y^2 - c*y^4 + d*(u y - x)
  have h₀ : Integrable (fun _ : ℝ => r*x^4 - c) γ := integrable_const _
  have h₁ := (normalIntegrable 2).const_mul (2*s*x^2+2*c)
  have h₂ := (normalIntegrable 4).const_mul c
  have h₃ : Integrable (fun y => d*(u y-x)) γ := (hi.sub (integrable_const _)).const_mul _
  have hf : Integrable f γ := ((h₀.add h₁).sub h₂).add h₃
  have val : (∫ y, f y ∂γ) = r*x^4 + 2*s*x^2 - 8*s^2/(3*r) := by
    unfold f
    rw [integral_add (by exact (h₀.add h₁).sub h₂) h₃,
      integral_sub (by exact h₀.add h₁) h₂, integral_add h₀ h₁, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sub hi (integrable_const x), he]
    norm_num [normalMoment, gm, c]
    ring
  rw [← val]
  refine integral_mono hf (by exact (hu.const_mul r).add (hm.const_mul (2*s))) ?_
  intro y
  dsimp only [f,c,d]
  linarith only [tangent hr hs x y (u y)]

theorem tradeoff {u : Ω → ℝ} (h : Feasible u) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    3*r + 2*s - 8*s^2/(3*r) ≤ r*F u + 2*s*M u := by
  have i₁ := h.fourth.const_mul r
  have i₂ := (mixInt h).const_mul (2*s)
  let f := fun z : Ω => r*u z^4 + 2*s*(u z^2*z.2^2)
  have hi : Integrable f μ := i₁.add i₂
  have e : (∫ z, f z ∂μ) = r*F u + 2*s*M u := by
    unfold f F M
    rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul]
  let g := fun x : ℝ => r*x^4 + 2*s*x^2 - 8*s^2/(3*r)
  have j₁ := (normalIntegrable 4).const_mul r
  have j₂ := (normalIntegrable 2).const_mul (2*s)
  have hg : Integrable g γ := (j₁.add j₂).sub (integrable_const _)
  have v : (∫ x, g x ∂γ) = 3*r + 2*s - 8*s^2/(3*r) := by
    unfold g
    rw [integral_sub (by exact j₁.add j₂) (integrable_const _), integral_add j₁ j₂,
      integral_const_mul, integral_const_mul]
    norm_num [normalMoment,gm]
    ring
  rw [← v, ← e, integral_prod f hi]
  apply integral_mono_ae hg hi.integral_prod_left
  filter_upwards [h.int.prod_right_ae, h.fourth.prod_right_ae, (mixInt h).prod_right_ae,
    h.conditional] with x hx h₁ h₂ h₃
  exact conditional_bound hr hs x (fun y => u (x,y)) hx h₁ h₂ h₃

theorem excess {u : Ω → ℝ} (h : Feasible u) : 3 ≤ F u := by
  have hh := tradeoff h (r := 1) (s := 0) (by norm_num) (by norm_num)
  norm_num at hh
  exact hh

theorem trialUpper {u : Ω → ℝ} (h : Feasible u) (a b : ℝ) :
    L₄ a b ≤ price a b u := by
  apply csInf_le _ (Set.mem_image_of_mem _ h)
  refine ⟨0, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

end TransportAudit.Ordered
