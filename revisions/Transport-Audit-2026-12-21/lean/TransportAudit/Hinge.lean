import TransportAudit.Sharp

/-! A differentiable potential with two choices of curvature and no corner in the derivative. -/
noncomputable section
namespace TransportAudit.Reference
open Filter Topology
open scoped NNReal InnerProductSpace

def posSq (t : ℝ) := (max 0 t)^2

lemma pos_deriv (t : ℝ) : HasDerivAt posSq (2*max 0 t) t := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [max_eq_left h.le, mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [posSq,max_eq_left (le_of_lt (show z < 0 from hz))]
  · subst t
    rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have e (z : ℝ) : z⁻¹ • (posSq (0 + z) - posSq 0) = max 0 z := by
      rcases le_or_gt z 0 with h|h
      · simp [posSq,max_eq_left h]
      · simp [posSq,max_eq_right h.le,smul_eq_mul,sq,h.ne']
    simp_rw [e]
    have hc : Continuous (fun z : ℝ => max 0 z) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  · rw [max_eq_right h.le]
    have hf : HasDerivAt (fun z : ℝ => z^2) (2*t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [posSq,max_eq_right (le_of_lt (show 0 < z from hz))]

def potential (K m x z : ℝ) :=
  (-m/2)*z^2 - ((K-m)/2)*(posSq (z-x) + posSq (-z-x))
def outside (x z : ℝ) := max 0 (z-x) - max 0 (-z-x)
def gradient (K m x z : ℝ) := -m*z - (K-m)*outside x z

lemma onLine {f u : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (u t) t) (t : ℝ) :
    HasFDerivAt f (innerSL ℝ (u t)) t := by
  exact (hd t).hasFDerivAt

lemma gradient_deriv (K m x t : ℝ) :
    HasDerivAt (potential K m x) (gradient K m x t) t := by
  have a := (pos_deriv (t-x)).comp t ((hasDerivAt_id' t).sub_const x)
  have b := (pos_deriv (-t-x)).comp t ((hasDerivAt_id' t).neg.sub_const x)
  have h := (((hasDerivAt_id' t).pow 2).const_mul (-m/2)).sub
    ((a.add b).const_mul ((K-m)/2))
  convert! h using 1
  simp only [gradient,outside]
  push_cast
  ring

lemma outside_diff {x z w : ℝ} (hx : 0 ≤ x) (h : w ≤ z) :
    0 ≤ outside x z - outside x w ∧ outside x z - outside x w ≤ z-w := by
  unfold outside
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma lip_gradient {K : ℝ≥0} {m x : ℝ} (hm : 0 ≤ m) (hm' : m ≤ K) (hx : 0 ≤ x) :
    LipschitzWith K (gradient K m x) := by
  have est (z w : ℝ) (h : w ≤ z) :
      dist (gradient K m x z) (gradient K m x w) ≤ (K:ℝ) * dist z w := by
    obtain ⟨hl,hu⟩ := outside_diff hx h
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
    unfold gradient
    have H₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm')
    have H₂ := mul_nonneg (sub_nonneg.mpr hm') hl
    have H₃ := mul_nonneg hm (sub_nonneg.mpr h)
    apply abs_le.mpr
    constructor <;> linarith
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rcases le_total w z with h|h
  · exact est z w h
  · rw [dist_comm,dist_comm z w]
    exact est w z h

end TransportAudit.Reference
