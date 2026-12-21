import TransportAudit.Arrays
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The Gaussian input to the quartic is derived from the moment generating function. -/
noncomputable section
namespace TransportAudit.Arrays

open ProbabilityTheory MeasureTheory
def γ : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

private theorem dom (t : ℝ) : t ∈ interior (integrableExpSet id γ) := by
  simp [γ, integrableExpSet_id_gaussianReal]

private def d (n : ℕ) := iteratedDeriv n (mgf id γ)

private lemma derivative (n : ℕ) (t : ℝ) :
    HasDerivAt (d n) (d (n + 1) t) t := by
  unfold d
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv_mgf (dom t) n).hasDerivAt

private lemma recD (n : ℕ) :
    d (n+1) = fun t => t * d n t + (n : ℝ) * d (n-1) t := by
  induction n with
  | zero =>
    funext t
    have e : d 0 = fun t => Real.exp (t^2/2) := by
      simp [d, γ, mgf_id_gaussianReal]
    have h := derivative 0 t
    rw [e] at h
    have h' := (((hasDerivAt_id' t).pow 2).div_const 2).exp
    rw [h.unique h', e]
    norm_num
    ring
  | succ n ih =>
    funext t
    have h := derivative (n+1) t
    rw [ih] at h
    have h' := ((hasDerivAt_id' t).mul (derivative n t)).add
      ((derivative (n-1) t).const_mul (n : ℝ))
    rw [h.unique h']
    dsimp
    cases n with
    | zero => norm_num; ring
    | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ]; ring

theorem normalMoment (n : ℕ) : (∫ x, x ^ n ∂γ) = gm n := by
  have H (k : ℕ) : (∫ x, x ^ k ∂γ) = d k 0 :=
    (iteratedDeriv_mgf_zero (dom 0) k).symm
  rw [H]
  match n with
  | 0 => simp [d, γ, mgf_id_gaussianReal, gm]
  | 1 => simp [recD 0, gm]
  | k+2 =>
    rw [recD (k+1)]
    simp only [Nat.add_sub_cancel, ← H k, normalMoment k]
    simp [gm]

theorem normalIntegrable (n : ℕ) : Integrable (fun x : ℝ => x ^ n) γ := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (dom 0) n

/-- Extension is used only as a linear bookkeeping device. Its values off the
    subspace of integrable functions play no part in the argument. -/
theorem integralExtension {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    ∃ L : (Ω → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  let S : Submodule ℝ (Ω → ℝ) := {
    carrier := {f | Integrable f μ}
    add_mem' := fun hf hg => Integrable.add hf hg
    smul_mem' := fun c _ hf => Integrable.smul c hf
    zero_mem' := integrable_zero _ _ _ }
  let F : S →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f.val x ∂μ
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨L,hL⟩ := F.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun hL (⟨f,hf⟩ : S)⟩

private theorem intMon (i j : ℕ) : Integrable (mon i j) (γ.prod γ) :=
  (normalIntegrable i).mul_prod (normalIntegrable j)

set_option maxHeartbeats 6000000 in
theorem costIntegrable (t : ℝ) : Integrable (cost t) (γ.prod γ) := by
  rw [expand]
  unfold c0 c1 c2 c3 c4
  repeat' first | exact intMon _ _ | apply Integrable.add | apply Integrable.smul

/-- No moment or linearity assumptions remain. -/
theorem gaussianQuartic (t : ℝ) :
    (∫ z, cost t z ∂γ.prod γ) =
      128/81 - 640*t/27 + 144128*t^2/9 - 3885056*t^3 + 760471104*t^4 := by
  obtain ⟨L,hL⟩ := integralExtension (γ.prod γ)
  have moments (i j : ℕ) : L (mon i j) = gm i * gm j := by
    rw [hL _ (intMon i j), ← normalMoment i, ← normalMoment j]
    exact integral_prod_mul (fun x : ℝ => x ^ i) (fun y : ℝ => y ^ j)
  rw [← hL _ (costIntegrable t)]
  exact quartic L moments t

theorem gaussianGain :
    (∫ z, cost (1/1000) z ∂γ.prod γ) < 156944/100000 ∧
    156944/100000 < (∫ z, cost 0 z ∂γ.prod γ) := by
  rw [gaussianQuartic, gaussianQuartic]
  norm_num

end TransportAudit.Arrays
