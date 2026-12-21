import TransportAudit.FiveProduct
import TransportAudit.FiveMatrix
import TransportAudit.FiveCertificate

noncomputable section
namespace TransportAudit.Five

open scoped NNReal

lemma radius_nonneg : 0 ≤ radius := by decide +kernel

lemma center_step :
    dist (step (asReal center)) (asReal center) ≤ (radius : ℝ) / 2 := by
  have hn := radius_nonneg
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  have hv := form_valid (c := center) hn (iteration i)
  change |(iteration i).eval (asReal center) - (center i : ℝ)| ≤ _
  rw [hv.atCenter]
  exact_mod_cast (all_checked i).1

lemma step_lip (x : Point) (hx : x ∈ cube center radius)
    (y : Point) (hy : y ∈ cube center radius) :
    dist (step x) (step y) ≤ (1/2 : ℝ) * dist x y := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq, dist_eq_norm]
  have hv := form_valid (c := center) radius_nonneg (iteration i)
  exact (hv.lip x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by
      have hl := Rat.cast_le (K := ℝ) |>.mpr (all_checked i).2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hl) (norm_nonneg _))

lemma step_maps : Set.MapsTo step (cube center radius) (cube center radius) := by
  have hd : 0 ≤ (radius : ℝ) := by exact_mod_cast radius_nonneg
  intro x hx
  apply Metric.mem_closedBall.mpr
  refine (dist_triangle _ (step (asReal center)) _).trans ?_
  linarith only [step_lip x hx _ (Metric.mem_closedBall_self hd),
    center_step, Metric.mem_closedBall.mp hx]

theorem unique_root : ∃! x, x ∈ cube center radius ∧ system x = 0 := by
  have hd : 0 ≤ (radius : ℝ) := by exact_mod_cast radius_nonneg
  let S := cube center radius
  let F : S → S := step_maps.restrict _ _ _
  have cs : IsClosed S := Metric.isClosed_closedBall
  let : CompleteSpace S := cs.completeSpace_coe
  let : Nonempty S := ⟨⟨asReal center, Metric.mem_closedBall_self hd⟩⟩
  have hc : ContractingWith (1/2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (step x.val) (step y.val) ≤ _ * dist x.val y.val
    simpa using step_lip x.val x.property y.val y.property
  let z := ContractingWith.fixedPoint F hc
  have hz : F z = z := hc.fixedPoint_isFixedPt
  refine ⟨z.val, ⟨z.property, (step_iff z.val).mp (congrArg Subtype.val hz)⟩, ?_⟩
  rintro x ⟨hx, h⟩
  let w : S := ⟨x, hx⟩
  have hw : F w = w := Subtype.ext ((step_iff x).mpr h)
  exact congrArg Subtype.val (hc.fixedPoint_unique hw)

end TransportAudit.Five
