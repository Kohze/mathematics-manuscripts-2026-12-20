import TransportAudit.Pairs
import TransportAudit.Hinge

/-! Exact endpoint examples for the same probability measures, gradients and distance
    as the inequality in sharpReference. K is a Lipschitz bound, and can be zero. -/
noncomputable section
namespace TransportAudit.Reference
open MeasureTheory
open scoped NNReal InnerProductSpace

def Attains (K : ℝ≥0) (R b e : ℝ) : Prop :=
  ∃ (σ ν : Measure ℝ) (φ u : ℝ → ℝ),
    IsProbabilityMeasure σ ∧ IsProbabilityMeasure ν ∧
    MemLp id 2 σ ∧ MemLp id 2 ν ∧
    (∀ x, HasFDerivAt φ (innerSL ℝ (u x)) x) ∧ LipschitzWith K u ∧
    W₂ σ ν = R ∧ rms σ u = b ∧
    W₂ (σ.map (move u)) ν ^ 2 - R^2 - b^2 +
      2*((∫ y, φ y ∂ν) - ∫ x, φ x ∂σ) = e

variable {K : ℝ≥0} {R b : ℝ}

lemma simple_endpoint (hR : 0 ≤ R) (hb : 0 ≤ b) (s : ℝ) (hs : |s| ≤ K) :
    Attains K R b (s*R^2) := by
  let φ := fun z : ℝ => b*z + s/2*z^2
  let u := fun z : ℝ => b+s*z
  have grad (z : ℝ) : HasDerivAt φ (u z) z := by
    have H := ((hasDerivAt_id' z).const_mul b).add (((hasDerivAt_id' z).pow 2).const_mul (s/2))
    convert! H using 1
    unfold u
    push_cast
    ring
  have lip : LipschitzWith K u := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.dist_eq,Real.dist_eq]
    unfold u
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  refine ⟨pair 0 0,pair R R,φ,u,inferInstance,inferInstance,pair_L2 _ _,pair_L2 _ _,
    onLine grad,lip,?_,?_,?_⟩
  · rw [samePoint,sub_zero,abs_of_nonneg hR]
  · unfold rms
    rw [pair_integral]
    simp only [u,mul_zero,add_zero,Real.norm_eq_abs,sq_abs]
    rw [show (b^2+b^2)/2 = b^2 by ring,Real.sqrt_sq hb]
  · have hm : Measurable (move u) := measurable_id.add lip.continuous.measurable
    rw [pair_map hm, samePoint, sq_abs, pair_integral, pair_integral]
    unfold φ move u
    ring

lemma even_potential (K m x z : ℝ) : potential K m x (-z) = potential K m x z := by
  unfold potential
  rw [neg_neg,neg_sq,add_comm (posSq (-z-x))]

lemma potential_increment {m x K : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hb : m*x = b) :
    2*(potential K m x (x+R)-potential K m x x) = -2*b*R-K*R^2 := by
  unfold potential posSq
  rw [show x+R-x = R by ring, max_eq_right hR, max_eq_left (by linarith : -(x+R)-x ≤ 0),
    sub_self, max_self, max_eq_left (by linarith : -x-x ≤ 0), ← hb]
  ring

lemma flipped_endpoint {x m : ℝ} (hR : 0 ≤ R) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hu : x ≤ b) (hm : 0 ≤ m) (hm' : m ≤ K) (hmx : m*x = b) :
    Attains K R b (-(K:ℝ)*R^2-((R+b)^2-(2*x+R-b)^2)) := by
  let φ := potential K m x
  let u := gradient K m x
  have lip : LipschitzWith K u := lip_gradient hm hm' hx
  have hp : u x = -b := by
    simp [u, gradient, outside, max_eq_left (by linarith : -x-x ≤ 0),hmx]
  have hn : u (-x) = b := by
    simp [u, gradient, outside, max_eq_left (by linarith : -x-x ≤ 0),hmx]
  refine ⟨pair x (-x),pair (x+R) (-(x+R)),φ,u,inferInstance,inferInstance,pair_L2 _ _,
    pair_L2 _ _,onLine (gradient_deriv _ _ _),lip,?_,?_,?_⟩
  · rw [radii hx (by linarith),add_sub_cancel_left,abs_of_nonneg hR]
  · unfold rms
    rw [pair_integral]
    simp only [hp,hn,Real.norm_eq_abs,sq_abs,neg_sq]
    rw [show (b^2+b^2)/2 = b^2 by ring,Real.sqrt_sq hb]
  · have hm' : Measurable (move u) := measurable_id.add lip.continuous.measurable
    have e : (pair x (-x)).map (move u) = pair (b-x) (-(b-x)) := by
      rw [pair_map hm',move,move,hp,hn,show -x+b=b-x by ring, show x + -b = -(b-x) by ring]
      unfold pair
      rw [add_comm]
    unfold φ
    rw [e,radii (sub_nonneg.mpr hu) (by linarith),sq_abs,pair_integral,pair_integral,
      even_potential,even_potential]
    linarith only [potential_increment (K := (K:ℝ)) hR hx hmx]

theorem attainment (K : ℝ≥0) (hR : 0 ≤ R) (hb : 0 ≤ b) :
    Attains K R b (-((K:ℝ)*R^2) - loss K R b) ∧ Attains K R b ((K:ℝ)*R^2) := by
  refine ⟨?_, simple_endpoint hR hb K (by simp)⟩
  unfold loss
  split
  next h =>
    rw [sub_zero, ← neg_mul]
    exact simple_endpoint hR hb (-(K:ℝ)) (by simp)
  next h =>
    have hK : 0 < (K:ℝ) := by linarith
    have hdiv : 2*b/(K:ℝ) = 2*(b/K) := by ring
    rw [hdiv]
    by_cases hn : 0 ≤ R + 2*(b/(K:ℝ)) - b
    · have h₀ : b/(K:ℝ) ≤ b := (div_le_iff₀ hK).mpr (by nlinarith)
      rw [max_eq_right hn, add_comm R (2*(b/(K:ℝ))), ← neg_mul]
      exact flipped_endpoint hR hb (by positivity) h₀ hK.le le_rfl (mul_div_cancel₀ _ hK.ne')
    · let x := (b-R)/2
      have h₀ : b/(K:ℝ) < x := by unfold x; linarith
      have hx : 0 < x := lt_of_le_of_lt (by positivity) h₀
      have h₁ : b/x ≤ (K:ℝ) := (div_le_iff₀ hx).mpr (by
        rw [mul_comm]
        exact ((div_lt_iff₀ hK).mp h₀).le)
      have endpt := flipped_endpoint hR hb hx.le (by unfold x; linarith)
        (by positivity) h₁ (div_mul_cancel₀ _ hx.ne')
      rwa [max_eq_left (le_of_not_ge hn), ← neg_mul, ← show 2*x+R-b = 0 by unfold x; ring]

end TransportAudit.Reference
