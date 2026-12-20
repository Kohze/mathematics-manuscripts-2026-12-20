import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import GraphWords
import ShellMoment

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal
noncomputable section
namespace Kernel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem derivative_L1 (F G : ℝ → Ω → ℂ) (f g : ℝ → Lp ℂ 1 μ)
    (hf : ∀ t, ⇑(f t) =ᵐ[μ] F t) (hg : ∀ t, ⇑(g t) =ᵐ[μ] G t)
    (hm : ∀ t, AEStronglyMeasurable (F t) μ)
    (hm' : ∀ t, AEStronglyMeasurable (G t) μ)
    (hd : ∀ t x, HasDerivAt (fun v => F v x) (G t x) t)
    (t : ℝ) (b : Ω → ℝ) (hb : Integrable b μ)
    (hbound : ∀ v ∈ Metric.ball t 1, ∀ x, ‖G v x‖ ≤ b x) :
    HasDerivAt f (g t) t := by
  let err := fun (h : ℝ) (x : Ω) => ‖h⁻¹ • (F (t+h) x - F t x) - G t x‖
  have meas : ∀ h, AEStronglyMeasurable (err h) μ := fun h =>
    ((((hm _).sub (hm t)).const_smul h⁻¹).sub (hm' t)).norm
  have ht : t ∈ Metric.ball t 1 := Metric.mem_ball_self one_pos
  have dom : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ x ∂μ, ‖err h x‖ ≤ b x + b x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) one_pos)] with h hne hlt
    have hn : h ≠ 0 := hne
    have step : t+h ∈ Metric.ball t 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hlt
    refine ae_of_all _ fun x => ?_
    unfold err
    rw [norm_norm]
    apply norm_sub_le_of_le _ (hbound t ht x)
    have est := (convex_ball t (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun v => F v x) (fun v _ => (hd v x).differentiableAt)
      (fun v hv => by rw [(hd v x).deriv]; exact hbound v hv x) ht step
    rw [norm_smul,norm_inv]
    rw [add_sub_cancel_left] at est
    exact (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ ‖h‖⁻¹)).trans
      (le_of_eq (by rw [mul_comm (b x),← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),one_mul]))
  have lim : ∀ᵐ x ∂μ, Tendsto (fun h => err h x) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
    refine ae_of_all _ fun x => ?_
    simpa [err] using ((hasDerivAt_iff_tendsto_slope_zero.mp (hd t x)).sub
      (tendsto_const_nhds (x := G t x))).norm
  have result := tendsto_integral_filter_of_dominated_convergence
    (F := err) (f := fun _ => (0:ℝ)) (fun x => b x + b x)
    (Eventually.of_forall meas) dom (hb.add hb) lim
  rw [integral_zero] at result
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  apply result.congr'
  refine Eventually.of_forall fun h => ?_
  dsimp only
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h⁻¹ • (f (t+h) - f t)) (g t),
    Lp.coeFn_smul h⁻¹ (f (t+h) - f t),Lp.coeFn_sub (f (t+h)) (f t),
    hf (t+h), hf t, hg t] with x e1 e2 e3 e4 e5 e6
  simp only [err,e1, Pi.sub_apply,e2,Pi.smul_apply,e3,e4,e5,e6]

#print axioms derivative_L1
end Kernel

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal
namespace Kernel
open LineDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polynomial weight-majorant at a chosen center. -/
def Fits (w : E → ℝ) (M : ℕ) (C : ℝ) (z : E) : Prop :=
  ∀ x, ‖w x‖ ≤ C * (1 + ‖x + z‖) ^ M

def jet (φ : 𝓢(E,ℂ)) (u : E) (j : ℕ) : 𝓢(E,ℂ) :=
  iteratedLineDerivOp (fun _ : Fin j => u) φ

def row (φ : 𝓢(E,ℂ)) (w : E → ℝ) (u : E) (j : ℕ) (v : ℝ) (x : E) : ℂ :=
  w x • jet φ u j (x + v • u)

theorem row_derivative (φ : 𝓢(E,ℂ)) (w : E → ℝ) (u : E) (j : ℕ) (v : ℝ) (x : E) :
    HasDerivAt (fun t => row φ w u j t x) (row φ w u (j+1) v x) v := by
  have ha : HasDerivAt (fun t : ℝ => x + t • u) u v := by
    simpa using ((hasDerivAt_id' v).smul_const u).const_add x
  have hb := ((jet φ u j).hasFDerivAt _).comp_hasDerivAt v ha
  have ej : jet φ u (j+1) = lineDerivOp u (jet φ u j) := by
    unfold jet
    rw [iteratedLineDerivOp_succ_left]
    rfl
  unfold row
  rw [ej,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact hb.const_smul (w x)

theorem jet_bound (φ : 𝓢(E,ℂ)) (u x : E) (j : ℕ) :
    ‖jet φ u j x‖ ≤ ‖iteratedFDeriv ℝ j φ x‖ * ‖u‖^j := by
  unfold jet
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  simpa using (iteratedFDeriv ℝ j φ x).le_opNorm (fun _ => u)

def mass (φ : 𝓢(E,ℂ)) (L n : ℕ) : ℝ :=
  2 ^ L * ((Finset.Iic (L,n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) φ

theorem mass_pos (φ : 𝓢(E,ℂ)) (L n : ℕ) : 0 ≤ mass φ L n := by
  exact mul_nonneg (by positivity) (apply_nonneg _ _)

def fall (d : ℕ) (x : E) := ((1 + ‖x‖)^d)⁻¹

omit [NormedSpace ℝ E] in
theorem fall_pos (d : ℕ) (x : E) : 0 ≤ fall d x := by unfold fall; positivity

theorem pointwise (φ : 𝓢(E,ℂ)) (w : E → ℝ) (u : E) (j n M d : ℕ)
    (hj : j ≤ n) (C : ℝ) (hc : 0 ≤ C) (v : ℝ) (hw : Fits w M C (v • u)) (x : E) :
    ‖row φ w u j v x‖ ≤ C * mass φ (M+d) n * ‖u‖^j * fall d (x + v • u) := by
  let z := x + v • u
  have hφ : (1 + ‖z‖) ^ (M+d) * ‖iteratedFDeriv ℝ j φ z‖ ≤ mass φ (M+d) n :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M+d,n)) le_rfl hj φ z
  rw [row,norm_smul]
  refine le_trans (mul_le_mul (hw x) (jet_bound φ u z j) (norm_nonneg _) (by positivity)) ?_
  unfold fall
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hφ hc) (pow_nonneg (norm_nonneg u) j))
  dsimp only [z]
  rw [pow_add]
  exact le_of_eq (by ring)

omit [NormedSpace ℝ E] in
theorem shift (x z : E) (B : ℝ) (hz : ‖z‖ ≤ B) :
    1 + ‖x‖ ≤ (1 + B) * (1 + ‖x + z‖) := by
  have ht := norm_le_norm_add_norm_sub (x+z) x
  rw [add_sub_cancel_left] at ht
  nlinarith [mul_nonneg ((norm_nonneg _).trans hz) (norm_nonneg (x+z))]

omit [NormedSpace ℝ E] in
theorem shift_fit (w : E → ℝ) (M : ℕ) (C : ℝ) (hc : 0 ≤ C) (hw : Fits w M C 0)
    (z : E) (B : ℝ) (hz : ‖z‖ ≤ B) : Fits w M (C * (1+B)^M) z := by
  intro x
  have h := hw x
  rw [add_zero] at h
  rw [mul_assoc, ← mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (shift x z B hz) _) hc)

omit [NormedSpace ℝ E] in
theorem shift_fall (x z : E) (d : ℕ) (B : ℝ) (hz : ‖z‖ ≤ B) :
    fall d (x+z) ≤ (1+B)^d * fall d x := by
  unfold fall
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (shift x z B hz) _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integrable_fall (d : ℕ) (hd : Module.finrank ℝ E < d) :
    Integrable (fall d) μ := by
  have h : (Module.finrank ℝ E : ℝ) < d := by exact_mod_cast hd
  have eq : fall (E := E) d = fun x : E => (1 + ‖x‖) ^ (-(d:ℝ)) := by
    funext x
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), Real.rpow_natCast]
    rfl
  rw [eq]
  exact integrable_one_add_norm (μ := μ) h

theorem majorant (φ : 𝓢(E,ℂ)) (w : E → ℝ) (u : E) (j M : ℕ)
    (C : ℝ) (hc : 0 ≤ C) (hw : Fits w M C 0) (t : ℝ) :
    ∃ b : E → ℝ, Integrable b μ ∧ ∀ v ∈ Metric.ball t 1, ∀ x,
      ‖row φ w u j v x‖ ≤ b x := by
  let d := Module.finrank ℝ E + 1
  let B := (1 + ‖t‖) * ‖u‖
  have hB : 0 ≤ B := by unfold B; positivity
  let A := C * (1+B)^M * mass φ (M+d) j * ‖u‖^j
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (by positivity) (mass_pos _ _ _)) (by positivity)
  refine ⟨_, ((integrable_fall μ d (lt_add_one _)).const_mul ((1+B)^d)).const_mul A, ?_⟩
  intro v hv x
  have hv' : ‖v‖ ≤ 1 + ‖t‖ := by
    rw [Metric.mem_ball,dist_eq_norm] at hv
    have := norm_le_norm_add_norm_sub t v
    rw [norm_sub_rev] at this
    linarith
  have hz : ‖v • u‖ ≤ B := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hv' (norm_nonneg _)
  exact (pointwise φ w u j j M d le_rfl _ (by positivity) v
    (shift_fit w M C hc hw _ B hz) x).trans
    (mul_le_mul_of_nonneg_left (shift_fall x _ d B hz) hA)

#print axioms row_derivative
#print axioms jet_bound
#print axioms mass_pos
#print axioms fall_pos
#print axioms pointwise
#print axioms shift
#print axioms shift_fit
#print axioms shift_fall
#print axioms integrable_fall
#print axioms majorant
end Kernel

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal
namespace Kernel
open LineDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Weight (E : Type*) [NormedAddCommGroup E] where
  w : E → ℝ
  cont : Continuous w
  growth : ∃ M C, 0 ≤ C ∧ Fits w M C 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mem (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (j : ℕ) (v : ℝ) :
    MemLp (row φ w.w u j v) 1 μ := by
  obtain ⟨M,C,hc,hw⟩ := w.growth
  obtain ⟨b,hb,hdom⟩ := majorant μ φ w.w u j M C hc hw v
  have h : Continuous (row φ w.w u j v) :=
    w.cont.smul ((jet φ u j).continuous.comp (continuous_id.add continuous_const))
  exact memLp_one_iff_integrable.mpr (hb.mono' h.aestronglyMeasurable
    (ae_of_all _ (hdom v (Metric.mem_ball_self one_pos))))

def curve (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (j : ℕ) (v : ℝ) : Lp ℂ 1 μ :=
  (mem μ φ w u j v).toLp _

theorem curve_hasDeriv (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (j : ℕ) (t : ℝ) :
    HasDerivAt (curve μ φ w u j) (curve μ φ w u (j+1) t) t := by
  obtain ⟨M,C,hc,hw⟩ := w.growth
  obtain ⟨b,hb,hdom⟩ := majorant μ φ w.w u (j+1) M C hc hw t
  exact derivative_L1 (row φ w.w u j) (row φ w.w u (j+1)) _ _
    (fun v => (mem μ φ w u j v).coeFn_toLp) (fun v => (mem μ φ w u (j+1) v).coeFn_toLp)
    (fun v => (mem μ φ w u j v).aestronglyMeasurable) (fun v => (mem μ φ w u (j+1) v).aestronglyMeasurable)
    (row_derivative φ w.w u j) t b hb hdom

theorem iterates (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (j : ℕ) :
    iteratedDeriv j (curve μ φ w u 0) = curve μ φ w u j := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun v => (curve_hasDeriv μ φ w u j v).deriv

theorem smooth (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (n : ℕ) :
    ContDiff ℝ n (curve μ φ w u 0) := by
  apply contDiff_of_differentiable_iteratedDeriv (n := (n : ℕ∞))
  intro j _
  rw [iterates]
  exact fun v => (curve_hasDeriv μ φ w u j v).differentiableAt

theorem row_norm (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (j n M d : ℕ)
    (hj : j ≤ n) (hd : Module.finrank ℝ E < d) (C : ℝ) (hc : 0 ≤ C)
    (v : ℝ) (hw : Fits w.w M C (v • u)) :
    ‖curve μ φ w u j v‖ ≤
      C * mass φ (M+d) n * (∫ x, fall d x ∂μ) * ‖u‖^j := by
  let a := C * mass φ (M+d) n * ‖u‖^j
  have hi := integrable_fall μ d hd
  have hshift : Integrable (fun x => a * fall d (x + v • u)) μ :=
    (((measurePreserving_add_right μ (v • u)).integrable_comp hi.1).mpr hi).const_mul a
  calc
    _ = ∫ x, ‖row φ w.w u j v x‖ ∂μ := by
      rw [L1.norm_eq_integral_norm]
      exact integral_congr_ae (Eventually.mono (mem μ φ w u j v).coeFn_toLp
        fun x hx => congrArg norm hx)
    _ ≤ ∫ x, a * fall d (x + v • u) ∂μ :=
      integral_mono (memLp_one_iff_integrable.mp (mem μ φ w u j v)).norm hshift
        (pointwise φ w.w u j n M d hj C hc v hw)
    _ = _ := by
      rw [integral_const_mul, integral_add_right_eq_self (fall d) (v • u)]
      unfold a
      ring

theorem curve_regular (φ : 𝓢(E,ℂ)) (w : Weight E) (u : E) (n M d : ℕ)
    (hd : Module.finrank ℝ E < d) (C T : ℝ) (hc : 0 ≤ C) (ht : ‖u‖ ≤ T)
    (hw : ∀ v ∈ Icc (0:ℝ) 1, Fits w.w M C (v • u)) :
    ShellTaylor.Regular (curve μ φ w u 0) n
      (C * mass φ (M+d) (n+1) * (∫ x, fall d x ∂μ)) T := by
  constructor
  · intro j _
    simpa using (smooth μ φ w u (j+1)).contDiffOn (s := Icc (0:ℝ) 1)
  intro j hj v hv
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (smooth μ φ w u j).contDiffAt hv, iterates]
  refine (row_norm μ φ w u j _ M d hj hd C hc v (hw v hv)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) ht j)
    (mul_nonneg (mul_nonneg hc (mass_pos _ _ _)) (integral_nonneg (fall_pos d)))

#print axioms mem
#print axioms curve_hasDeriv
#print axioms iterates
#print axioms smooth
#print axioms row_norm
#print axioms curve_regular
end Kernel

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal
namespace Kernel
open LineDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def poly (Y : E) (M : ℕ) (s : ℝ) (x : E) := (1 + ‖Y + s⁻¹ • x‖) ^ M

theorem poly_fits (Y W : E) (M : ℕ) (s B : ℝ) (hs : 1 ≤ s) (hB : ‖W‖ ≤ B)
    (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) :
    Fits (poly Y M s) M ((1 + ‖Y‖ + B)^M) (v • (s • W)) := by
  intro x
  have hs0 : 0 < s := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h₁ : ‖v • W‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv.2).trans hB
  let z := x + v • (s • W)
  have he : Y + s⁻¹ • x = (Y - v • W) + s⁻¹ • z := by
    unfold z
    rw [smul_add, smul_comm s⁻¹ v, inv_smul_smul₀ hs0.ne']
    abel
  have h₂ : ‖s⁻¹ • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs)
  rw [poly, Real.norm_eq_abs, abs_of_nonneg (by positivity),← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [he]
  change 1 + ‖Y - v • W + s⁻¹ • z‖ ≤ (1 + ‖Y‖ + B) * (1 + ‖z‖)
  nlinarith [norm_add_le (Y-v • W) (s⁻¹ • z),norm_sub_le Y (v • W),
    mul_nonneg (norm_nonneg Y) (norm_nonneg z),mul_nonneg hB0 (norm_nonneg z)]

def weight (Y : E) (M : ℕ) (s : ℝ) (hs : 1 ≤ s) : Weight E where
  w := poly Y M s
  cont := by unfold poly; fun_prop
  growth := by
    refine ⟨M,(1+‖Y‖+0)^M,by positivity,?_⟩
    simpa using poly_fits Y (0:E) M s 0 hs (by simp) 0 (left_mem_Icc.mpr zero_le_one)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

def cost (φ : 𝓢(E,ℂ)) (Y : E) (M n : ℕ) (B : ℝ) : ℝ :=
  (1 + ‖Y‖ + B)^M * mass φ (M + (Module.finrank ℝ E + 1)) (n+1) *
    (∫ x, fall (Module.finrank ℝ E + 1) x ∂μ)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem cost_nonneg (φ : 𝓢(E,ℂ)) (Y : E) (M n : ℕ) (B : ℝ) (hb : 0 ≤ B) :
    0 ≤ cost μ φ Y M n B :=
  mul_nonneg (mul_nonneg (by positivity) (mass_pos _ _ _)) (integral_nonneg (fall_pos _))

def shifted (φ : 𝓢(E,ℂ)) (Y W : E) (M : ℕ) (s : ℝ) (hs : 1 ≤ s) :=
  curve μ φ (weight Y M s hs) (s • W) 0

theorem normalized (φ : 𝓢(E,ℂ)) (Y W : E) (M n : ℕ) (A B s : ℝ)
    (hw : ‖W‖ ≤ A) (ha : A ≤ B) (hs : 1 ≤ s) :
    ShellTaylor.Regular (shifted μ φ Y W M s hs) n (cost μ φ Y M n B) (s*A) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hw.trans ha)
  have ht : ‖s • W‖ ≤ s * A := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ s)]
    exact mul_le_mul_of_nonneg_left hw (by linarith)
  exact curve_regular μ φ _ _ n M _ (lt_add_one _) _ _ (by positivity) ht
    (poly_fits Y W M s B hs (hw.trans ha))

#print axioms poly_fits
#print axioms cost_nonneg
#print axioms normalized
end Kernel

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace
namespace Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Frequency multiplier with the Mathlib positive inverse phase. -/
def multiplier (ψ : 𝓢(E,ℂ)) (Y W : E) (s v : ℝ) (ξ : E) : ℂ :=
  Real.fourierChar ⟪ξ, -Y + v • W⟫ • ψ (s⁻¹ • ξ)

theorem rescale (ψ : 𝓢(E,ℂ)) (Y W x : E) (s v : ℝ) (hs : 1 ≤ s) :
    (s ^ Module.finrank ℝ E)⁻¹ •
      𝓕⁻ (multiplier ψ Y W s v) (Y + s⁻¹ • x) =
        (𝓕⁻ ψ : 𝓢(E,ℂ)) (x + v • (s • W)) := by
  have hp : 0 < s := by linarith
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq,
    ← Measure.integral_comp_smul_of_nonneg volume _ s (hR := hp.le)]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  dsimp only [multiplier]
  rw [inv_smul_smul₀ hp.ne',← mul_smul,← Real.fourierChar.map_add_eq_mul,
    ← inner_add_right]
  congr 2
  rw [show Y + s⁻¹ • x + (-Y + v • W) = s⁻¹ • x + v • W by abel,
      real_inner_smul_left,← real_inner_smul_right,smul_add,smul_inv_smul₀ hp.ne',
      smul_comm s v]

theorem normalized_coe (ψ : 𝓢(E,ℂ)) (Y W : E) (M : ℕ) (s v : ℝ) (hs : 1 ≤ s) :
    ⇑(shifted volume (𝓕⁻ ψ) Y W M s hs v) =ᵐ[volume]
      (fun x => poly Y M s x • ((s ^ Module.finrank ℝ E)⁻¹ •
        𝓕⁻ (multiplier ψ Y W s v) (Y + s⁻¹ • x))) := by
  refine (mem volume (𝓕⁻ ψ) (weight Y M s hs) (s • W) 0 v).coeFn_toLp.trans ?_
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [rescale ψ Y W x s v hs]
  simp [row, jet, weight]

/-- Uniform in the scales, with no derivative hypotheses on the curve.
A single Schwartz profile may include a frequency monomial. -/
theorem fourier_series (ψ : 𝓢(E,ℂ)) (Y W : E) (M : ℕ)
    (S : LocalShell.Scales) (hs : ∀ i, 1 ≤ S.s i)
    (I J : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty)
    (D K p r B : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p)
    (he : p = I.card + r) (size : (J.card:ℝ) ≤ K * D)
    (hw : ‖W‖ ≤ (∑ j ∈ J, y j) / D) (hb : (∑ j ∈ J, y j) / D ≤ B)
    (n : ℕ) (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1) :
    let f := fun i => shifted volume (𝓕⁻ ψ) Y W M (S.s i) (hs i)
    let u := fun i => (∏ j ∈ I, x j) * (‖ShellTaylor.residual (f i) n‖ / S.s i ^ r)
    Summable u ∧ ∑' i, u i ≤
      2 * cost volume (𝓕⁻ ψ) Y M n B *
        (LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n)) *
        ((∑ j ∈ I, x j ^ p) + K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D) := by
  exact ShellMoment.fractional_series S _ I J x y hx hy hi D K p r _ hd hk hp
    (cost_nonneg volume _ _ _ _ B ((norm_nonneg _).trans (hw.trans hb))) he size n hl hr
    (fun i => normalized volume _ _ _ _ _ _ _ _ hw hb (hs i))

#print axioms rescale
#print axioms normalized_coe
#print axioms fourier_series
end Kernel

open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace
namespace Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open LineDeriv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def hPhase (u ξ : E) : ℂ := 2 * Real.pi * Complex.I * (⟪ξ, u⟫ : ℂ)

def freqJet (ψ : 𝓢(E,ℂ)) (u : E) : ℕ → 𝓢(E,ℂ)
  | 0 => ψ
  | j+1 => (2 * Real.pi * Complex.I) •
    SchwartzMap.smulLeftCLM ℂ (inner ℝ · u) (freqJet ψ u j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem freqJet_apply (ψ : 𝓢(E,ℂ)) (u ξ : E) (j : ℕ) :
    freqJet ψ u j ξ = hPhase u ξ ^ j * ψ ξ := by
  induction j with
  | zero => simp [freqJet]
  | succ j ih =>
    have ht : (inner ℝ · u).HasTemperateGrowth := ((innerSL ℝ).flip u).hasTemperateGrowth
    simp [freqJet,ht,ih,hPhase,Complex.real_smul]
    ring

theorem inverse_jet (ψ : 𝓢(E,ℂ)) (u : E) (j : ℕ) :
    jet (𝓕⁻ ψ) u j = 𝓕⁻ (freqJet ψ u j) := by
  induction j with
  | zero => simp [jet,freqJet]
  | succ j ih =>
    have es : jet (𝓕⁻ ψ) u (j+1) = lineDerivOp u (jet (𝓕⁻ ψ) u j) := by
      unfold jet
      rw [iteratedLineDerivOp_succ_left]
      rfl
    rw [es,ih,SchwartzMap.lineDerivOp_fourierInv_eq,freqJet]

def osc (ψ : 𝓢(E,ℂ)) (x ξ : E) : ℂ := Real.fourierChar ⟪ξ,x⟫ • ψ ξ

theorem osc_int (ψ : 𝓢(E,ℂ)) (x : E) : Integrable (osc ψ x) := by
  have hc : Continuous (osc ψ x) := by
    unfold osc
    simp_rw [Circle.smul_def,Real.fourierChar_apply]
    fun_prop
  refine ψ.integrable.mono hc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  simp [osc]

theorem osc_inv (ψ : 𝓢(E,ℂ)) (x : E) :
    (∫ ξ, osc ψ x ξ) = (𝓕⁻ ψ : 𝓢(E,ℂ)) x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rfl

def remFun (ψ : 𝓢(E,ℂ)) (u : E) (n : ℕ) (ξ : E) : ℂ :=
  -LocalDeletion.remainder n (-hPhase u ξ) * ψ ξ

def remWave (ψ : 𝓢(E,ℂ)) (u : E) (n : ℕ) (x ξ : E) : ℂ :=
  Real.fourierChar ⟪ξ,x⟫ • remFun ψ u n ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rem_zero (ψ : 𝓢(E,ℂ)) (u x : E) :
    remWave ψ u 0 x = fun ξ => osc ψ (x + u) ξ - osc ψ x ξ := by
  funext ξ
  unfold remWave remFun osc
  have he : Complex.exp (hPhase u ξ) = (Real.fourierChar ⟪ξ,u⟫ : ℂ) := by
    rw [Real.fourierChar_apply]
    congr 1
    unfold hPhase
    push_cast
    ring
  simp only [LocalDeletion.remainder,Finset.range_zero,Finset.sum_empty,sub_zero,neg_neg,
    he,inner_add_right,Real.fourierChar.map_add_eq_mul,Circle.smul_def,Circle.coe_mul,
    smul_eq_mul]
  ring

def coeff (n : ℕ) : ℝ := ((n + 1 : ℝ) * n.factorial)⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rem_succ (ψ : 𝓢(E,ℂ)) (u x : E) (n : ℕ) :
    remWave ψ u (n+1) x = fun ξ =>
      remWave ψ u n x ξ - coeff n • osc (freqJet ψ u (n+1)) x ξ := by
  funext ξ
  simp only [remWave,remFun,osc,LocalDeletion.next_term n,LocalDeletion.term,
    neg_neg,Circle.smul_def,smul_eq_mul,Complex.real_smul,coeff,freqJet_apply,
    Nat.factorial_succ]
  push_cast
  ring

theorem rem_int (ψ : 𝓢(E,ℂ)) (u x : E) (n : ℕ) :
    Integrable (remWave ψ u n x) := by
  induction n with
  | zero =>
    rw [rem_zero]
    exact (osc_int _ _).sub (osc_int _ _)
  | succ n ih =>
    rw [rem_succ]
    exact ih.sub ((osc_int (freqJet ψ u (n+1)) x).smul (coeff n))

theorem inv_zero (ψ : 𝓢(E,ℂ)) (u x : E) :
    𝓕⁻ (remFun ψ u 0) x = (𝓕⁻ ψ : 𝓢(E,ℂ)) (x+u) - (𝓕⁻ ψ : 𝓢(E,ℂ)) x := by
  rw [Real.fourierInv_eq]
  change (∫ ξ, remWave ψ u 0 x ξ) = _
  rw [rem_zero,integral_sub (osc_int _ _) (osc_int _ _),osc_inv,osc_inv]

theorem inv_succ (ψ : 𝓢(E,ℂ)) (u x : E) (n : ℕ) :
    𝓕⁻ (remFun ψ u (n+1)) x = 𝓕⁻ (remFun ψ u n) x -
      coeff n • jet (𝓕⁻ ψ) u (n+1) x := by
  rw [Real.fourierInv_eq,Real.fourierInv_eq]
  change (∫ ξ, remWave ψ u (n+1) x ξ) = (∫ ξ, remWave ψ u n x ξ) - _
  rw [rem_succ]
  dsimp only
  have hi : Integrable (fun ξ => coeff n • osc (freqJet ψ u (n+1)) x ξ) :=
    (osc_int (freqJet ψ u (n+1)) x).smul (coeff n)
  rw [integral_sub (rem_int _ _ _ _) hi,
    integral_smul, osc_inv, inverse_jet]

theorem remainder_coe (ψ : 𝓢(E,ℂ)) (u : E) (w : Weight E) (n : ℕ) :
    ⇑(ShellTaylor.residual (curve volume (𝓕⁻ ψ) w u 0) n) =ᵐ[volume]
      (fun x => w.w x • 𝓕⁻ (remFun ψ u n) x) := by
  induction n with
  | zero =>
    rw [ShellTaylor.residual,taylor_within_zero_eval]
    filter_upwards [Lp.coeFn_sub (curve volume (𝓕⁻ ψ) w u 0 1)
      (curve volume (𝓕⁻ ψ) w u 0 0),
      (mem volume (𝓕⁻ ψ) w u 0 1).coeFn_toLp,
      (mem volume (𝓕⁻ ψ) w u 0 0).coeFn_toLp] with x hx h1 h0
    rw [hx,Pi.sub_apply]
    unfold curve
    rw [h1,h0,inv_zero]
    simp [row,jet,smul_sub]
  | succ n ih =>
    have step : ShellTaylor.residual (curve volume (𝓕⁻ ψ) w u 0) (n+1) =
        ShellTaylor.residual (curve volume (𝓕⁻ ψ) w u 0) n -
        coeff n • curve volume (𝓕⁻ ψ) w u (n+1) 0 := by
      rw [ShellTaylor.residual, taylorWithinEval_succ, ← sub_sub, sub_zero,one_pow,mul_one,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (smooth volume _ _ _ _).contDiffAt (left_mem_Icc.mpr zero_le_one), iterates]
      rfl
    rw [step]
    filter_upwards [Lp.coeFn_sub (ShellTaylor.residual (curve volume (𝓕⁻ ψ) w u 0) n)
      (coeff n • curve volume (𝓕⁻ ψ) w u (n+1) 0),
      Lp.coeFn_smul (coeff n) (curve volume (𝓕⁻ ψ) w u (n+1) 0),
      (mem volume (𝓕⁻ ψ) w u (n+1) 0).coeFn_toLp, ih] with x hx hs he hi
    rw [hx,Pi.sub_apply,hi,hs,Pi.smul_apply, inv_succ]
    unfold curve
    rw [he,row,zero_smul,add_zero,smul_sub,smul_comm (coeff n) (w.w x)]

theorem residual_norm (ψ : 𝓢(E,ℂ)) (Y W : E) (M n : ℕ) (s : ℝ) (hs : 1 ≤ s) :
    ‖ShellTaylor.residual (shifted volume (𝓕⁻ ψ) Y W M s hs) n‖ =
      ∫ x, ‖poly Y M s x • 𝓕⁻ (remFun ψ (s • W) n) x‖ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae (Eventually.mono (remainder_coe ψ (s • W) (weight Y M s hs) n)
    (fun x hx => congrArg norm hx))

theorem explicit_series (ψ : 𝓢(E,ℂ)) (Y W : E) (M : ℕ)
    (S : LocalShell.Scales) (hs : ∀ i, 1 ≤ S.s i)
    (I J : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty)
    (D K p r B : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p)
    (he : p = I.card + r) (size : (J.card:ℝ) ≤ K * D)
    (hw : ‖W‖ ≤ (∑ j ∈ J, y j) / D) (hb : (∑ j ∈ J, y j) / D ≤ B)
    (n : ℕ) (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1) :
    let u := fun i => (∏ j ∈ I, x j) * ((∫ z, ‖poly Y M (S.s i) z • 𝓕⁻ (remFun ψ (S.s i • W) n) z‖) / S.s i ^ r)
    Summable u ∧ ∑' i, u i ≤
      2 * cost volume (𝓕⁻ ψ) Y M n B *
        (LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n)) *
        ((∑ j ∈ I, x j ^ p) + K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D) := by
  have h := fourier_series ψ Y W M S hs I J x y hx hy hi D K p r B hd hk hp he size hw hb n hl hr
  dsimp only at h
  simp_rw [residual_norm] at h
  exact h

#print axioms freqJet_apply
#print axioms inverse_jet
#print axioms osc_int
#print axioms osc_inv
#print axioms rem_zero
#print axioms rem_succ
#print axioms rem_int
#print axioms inv_zero
#print axioms inv_succ
#print axioms remainder_coe
#print axioms residual_norm
#print axioms explicit_series
end Kernel
