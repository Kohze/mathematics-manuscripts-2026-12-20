import TransportAudit.Normal

/-! The two-axis fourth-power optimization in Ordered Costs.
    We rescale the first component by its positive standard deviation.
    In these units the feasible set is independent of the two variances. -/
noncomputable section
namespace TransportAudit.Ordered
open MeasureTheory TransportAudit.Arrays
abbrev Ω := ℝ × ℝ
abbrev μ := γ.prod γ

structure Feasible (u : Ω → ℝ) : Prop where
  int : Integrable u μ
  fourth : Integrable (fun z => u z ^ 4) μ
  conditional : ∀ᵐ x ∂γ, (∫ y, u (x,y) ∂γ) = x

def F (u : Ω → ℝ) := ∫ z, u z ^ 4 ∂μ
def M (u : Ω → ℝ) := ∫ z, u z ^ 2 * z.2 ^ 2 ∂μ
def price (a b : ℝ) (u : Ω → ℝ) := ∫ z, (a * u z ^ 2 + b * z.2 ^ 2)^2 ∂μ
def L₄ (a b : ℝ) := sInf (price a b '' {u | Feasible u})

lemma y4 : Integrable (fun z : Ω => z.2 ^ 4) μ := by
  simpa using (normalIntegrable 0).mul_prod (normalIntegrable 4)

lemma fourthY : (∫ z, z.2 ^ 4 ∂μ) = 3 := by
  have h := integral_prod_mul (μ := γ) (ν := γ) (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => y^4)
  norm_num [normalMoment, gm] at h
  exact h

lemma mixInt {u : Ω → ℝ} (h : Feasible u) :
    Integrable (fun z => u z ^ 2 * z.2 ^ 2) μ := by
  apply (h.fourth.add y4).mono'
  · exact (h.int.aestronglyMeasurable.pow 2).mul
      ((measurable_snd.pow_const 2).aestronglyMeasurable)
  filter_upwards with z
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (u z ^ 2 - z.2 ^ 2), sq_nonneg (u z ^ 2)]

lemma price_formula {u : Ω → ℝ} (h : Feasible u) (a b : ℝ) :
    price a b u = a^2 * F u + 2*a*b * M u + 3*b^2 := by
  have e (z : Ω) : (a * u z ^ 2 + b * z.2 ^ 2)^2 =
      (a^2 * u z ^ 4 + 2*a*b * (u z ^ 2 * z.2 ^ 2)) + b^2 * z.2 ^ 4 := by ring
  unfold price F M
  simp_rw [e]
  have i₁ := h.fourth.const_mul (a^2)
  have i₂ := (mixInt h).const_mul (2*a*b)
  rw [integral_add (by exact i₁.add i₂) (y4.const_mul (b^2)), integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, integral_const_mul, fourthY]
  ring

/-- A stronger tangent estimate than the first draft. For an input of
    opposite sign reflect it before applying the square completion. -/
lemma tangent {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (x y u : ℝ) :
    r*x^4 + 2*s*x^2*y^2 - (4*s^2/(3*r))*(y^2-1)^2 +
      (4*r*x^3+4*s*x)*(u-x) ≤ r*u^4 + 2*s*(u^2*y^2) := by
  have aux (w : ℝ) (hw : 0 ≤ x*w) :
      r*x^4 + 2*s*x^2*y^2 - (4*s^2/(3*r))*(y^2-1)^2 +
        (4*r*x^3+4*s*x)*(w-x) ≤ r*w^4 + 2*s*(w^2*y^2) := by
    have e : r*w^4 + 2*s*(w^2*y^2) - (r*x^4 + 2*s*x^2*y^2 - (4*s^2/(3*r))*(y^2-1)^2 +
        (4*r*x^3+4*s*x)*(w-x)) =
        r*(w-x)^2*(w^2+2*(x*w)) + 2*s*(w-x)^2*y^2 +
          (3*r*x*(w-x)+2*s*(y^2-1))^2/(3*r) := by
      field_simp
      ring
    rw [← sub_nonneg, e]
    positivity
  rcases le_total 0 (x*u) with h | h
  · exact aux u h
  · have hh := aux (-u) (by linarith)
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ r*x^2+s) h
    linarith only [hh, hn]

end TransportAudit.Ordered
