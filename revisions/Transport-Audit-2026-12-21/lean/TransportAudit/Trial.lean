import TransportAudit.Ordered
import TransportAudit.Weight

/-! Two families of explicit competitors: a polynomial and a Gaussian weight. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory TransportAudit.Arrays

def trial (f : ℝ → ℝ) (z : Ω) := z.1 * f z.2
structure Witness (f : ℝ → ℝ) : Prop where
  int : Integrable f γ
  fourth : Integrable (fun y => f y ^ 4) γ
  mean : (∫ y, f y ∂γ) = 1

theorem admissible {f : ℝ → ℝ} (h : Witness f) : Feasible (trial f) := by
  constructor
  · simpa [trial] using! (normalIntegrable 1).mul_prod h.int
  · simpa [trial, mul_pow] using (normalIntegrable 4).mul_prod h.fourth
  · filter_upwards with x
    simp [trial, integral_const_mul, h.mean]

theorem fourth_trial (f : ℝ → ℝ) : F (trial f) = 3 * ∫ y, f y^4 ∂γ := by
  unfold F trial
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun x : ℝ => x^4) (fun y => f y^4)]
  norm_num [normalMoment, gm]

theorem mixed_trial (f : ℝ → ℝ) : M (trial f) = ∫ y, y^2 * f y^2 ∂γ := by
  have e (z : Ω) : trial f z ^ 2 * z.2 ^ 2 = z.1^2 * (z.2^2 * f z.2^2) := by
    unfold trial
    ring
  unfold M
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => x^2) (fun y => y^2 * f y^2)]
  norm_num [normalMoment,gm]

def poly (y : ℝ) := (11-y^2)/10

lemma poly_exp (y : ℝ) : poly y ^ 4 =
    (14641 - 5324*y^2 + 726*y^4 - 44*y^6 + y^8)/10000 := by
  unfold poly
  ring

theorem polyWitness : Witness poly := by
  constructor
  · exact ((integrable_const 11).sub (normalIntegrable 2)).div_const 10
  · simp_rw [poly_exp]
    exact (((((integrable_const 14641).sub ((normalIntegrable 2).const_mul 5324)).add
      ((normalIntegrable 4).const_mul 726)).sub ((normalIntegrable 6).const_mul 44)).add
        (normalIntegrable 8)).div_const 10000
  · unfold poly
    rw [integral_div, integral_sub (integrable_const _) (normalIntegrable 2)]
    norm_num [normalMoment,gm]

theorem polyF : F (trial poly) = 1641/500 := by
  rw [fourth_trial]
  simp_rw [poly_exp]
  have i₁ := (normalIntegrable 2).const_mul 5324
  have i₂ := (normalIntegrable 4).const_mul 726
  have i₃ := (normalIntegrable 6).const_mul 44
  have i₀ : Integrable (fun _ : ℝ => (14641 : ℝ)) γ := integrable_const _
  rw [integral_div, integral_add (by exact ((i₀.sub i₁).add i₂).sub i₃) (normalIntegrable 8),
    integral_sub (by exact (i₀.sub i₁).add i₂) i₃,
    integral_add (by exact i₀.sub i₁) i₂, integral_sub i₀ i₁,
    integral_const_mul, integral_const_mul, integral_const_mul]
  norm_num [normalMoment,gm]

theorem polyM : M (trial poly) = 7/10 := by
  rw [mixed_trial]
  have e (y : ℝ) : y^2 * poly y^2 = (121*y^2 - 22*y^4 + y^6)/100 := by unfold poly; ring
  simp_rw [e]
  have i₁ := (normalIntegrable 2).const_mul 121
  have i₂ := (normalIntegrable 4).const_mul 22
  rw [integral_div, integral_add (by exact i₁.sub i₂) (normalIntegrable 6),
    integral_sub i₁ i₂, integral_const_mul, integral_const_mul]
  norm_num [normalMoment,gm]

end TransportAudit.Ordered
