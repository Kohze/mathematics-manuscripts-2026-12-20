import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum

/- Selected lemmas for Matched-plane observations and the Wilson trace defect.
   The paper gives the gauge and transfer arguments. -/
open MeasureTheory Real Finset
noncomputable section

namespace MatchedWall

-- One ordinary positive Gram block at fixed matched prefix.
theorem diag {d q : ℝ} (p : 0 < q) (gram : q^2 ≤ d) :
    0 ≤ √d-q ∧ 2*(√d-q) ≤ (d-q^2)/q := by
  have E := Real.sq_sqrt (le_trans (sq_nonneg _) gram)
  have L := Real.sqrt_nonneg d
  constructor
  · nlinarith
  · apply (le_div_iff₀ p).mpr
    nlinarith [sq_nonneg (√d-q)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem increment {d q : Ω → ℝ} (p : ∀ a, 0 < q a) (gram : ∀ a, (q a)^2 ≤ d a)
    (iq : Integrable q μ) (isq : Integrable (fun a => √(d a)) μ)
    (it : Integrable (fun a => (d a - (q a)^2)/q a) μ)
    (norm : (∫ a, q a ∂μ) = 1) :
    0 ≤ (∫ a, √(d a) ∂μ)-1 ∧
    2*((∫ a, √(d a) ∂μ)-1) ≤ ∫ a, (d a-(q a)^2)/q a ∂μ := by
  have u : Integrable (fun a => √(d a)-q a) μ := isq.sub iq
  rw [← norm, ← integral_sub isq iq, ← integral_const_mul]
  exact ⟨integral_nonneg (fun a => (diag (p a) (gram a)).1),
    integral_mono (u.const_mul 2) it (fun a => (diag (p a) (gram a)).2)⟩

-- Disintegrate a positive diagonal density and charge the reflected one-step excess.
theorem ratio
    (h r e : Ω → ℝ) (pos : ∀ z, 0 < h z)
    (ih : Integrable h μ) (ir : Integrable (fun z => h z*r z) μ)
    (ie : Integrable (fun z => h z*e z) μ)
    (old : 0 < ∫ z, h z ∂μ) (localCost : ∀ z, 2*(r z-1) ≤ e z) :
    2*((∫ z, h z*r z ∂μ)/(∫ z, h z ∂μ)-1) ≤
      (∫ z, h z*e z ∂μ)/(∫ z, h z ∂μ) := by
  have B : Integrable (fun z => h z*r z-h z) μ := ir.sub ih
  have H := integral_mono (B.const_mul 2) ie (fun z => by
    change 2*(h z*r z-h z) ≤ h z*e z
    linarith [mul_le_mul_of_nonneg_left (localCost z) (pos z).le])
  rw [integral_const_mul,integral_sub ir ih] at H
  apply (le_div_iff₀ old).mpr
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ old.ne',one_mul]
  exact H

theorem rootStep (p d : ℝ) (hp : 0 < p) :
    √(p*d) = √p * √d := Real.sqrt_mul hp.le d

-- A sequence of positive diagonal masses. No independence across stages.
theorem charge (n : ℕ) (A e : ℕ → ℝ) (pos : ∀ k, 0 < A k)
    (step : ∀ k < n, 2*(A (k+1)/A k-1) ≤ e k) :
    2*(log (A n) - log (A 0)) ≤ ∑ k ∈ range n, e k := by
  rw [← sum_range_sub (fun k => log (A k)) n,mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [← log_div (pos _).ne' (pos _).ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (div_pos (pos _) (pos _))) (by norm_num : (0:ℝ) ≤ 2)).trans (step _ (mem_range.mp hk))

end MatchedWall
#print axioms MatchedWall.diag
#print axioms MatchedWall.increment
#print axioms MatchedWall.ratio
#print axioms MatchedWall.rootStep
#print axioms MatchedWall.charge

namespace DiagonalNoise

-- l is the sum of the two separate OU generators, m the mixed trace.
theorem chain {t f df l m grad2 lf c : ℝ} (hf : 0 < f)
    (heat : 4*t*f*df = -l)
    (diag : 2*f*lf+2*grad2 = l+2*m)
    (cov : m-grad2 = t*f^2*c) :
    2*t*df = -lf + t*f*c := by
  apply mul_left_cancel₀ (show 2*f ≠ 0 by positivity)
  linear_combination heat + diag + 2*cov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem average {t : ℝ} (ht : 0 < t) (f df lf c : Ω → ℝ)
    (i : Integrable lf μ) (j : Integrable (fun x => f x*c x) μ)
    (zero : (∫ x, lf x ∂μ) = 0)
    (step : ∀ x, 2*t*df x = -lf x + t*(f x*c x)) :
    2*(∫ x, df x ∂μ)/(∫ x, f x ∂μ) = (∫ x, f x*c x ∂μ)/(∫ x, f x ∂μ) := by
  congr 1
  apply mul_left_cancel₀ ht.ne'
  rw [← mul_assoc, mul_comm t 2, ← integral_const_mul, ← integral_const_mul]
  simp_rw [step]
  have ni : Integrable (fun x => -lf x) μ := i.neg
  rw [integral_add ni (j.const_mul t), integral_neg, zero, neg_zero, zero_add]

theorem tangent {l r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    2*l - (r-1) - log u ≤ exp (2*l-log r)/u - 1 := by
  have H := log_le_sub_one_of_pos (div_pos (exp_pos (2*l-log r)) hu)
  rw [log_div (exp_pos _).ne' hu.ne',log_exp] at H
  linarith [log_le_sub_one_of_pos hr]

theorem endpoint [IsProbabilityMeasure μ] {a b cost : ℝ}
    (ha : 0 < a) (hb : 0 < b) (l r : Ω → ℝ)
    (pr : ∀ x, 0 < r x) (il : Integrable l μ) (ir : Integrable r μ)
    (ie : Integrable (fun x => exp (2*l x-log (r x))) μ)
    (stationary : (∫ x, r x ∂μ) = 1)
    (action : -3*cost ≤ ∫ x, l x ∂μ)
    (trial : (∫ x, exp (2*l x-log (r x)) ∂μ) ≤ a/b) :
    2*log b - 2*log a ≤ 12*cost := by
  have p := div_pos ha hb
  have H := integral_mono (((il.const_mul 2).sub (ir.sub (integrable_const 1))).sub
    (integrable_const (log (a/b)))) ((ie.div_const (a/b)).sub (integrable_const 1))
    (fun x => tangent (l := l x) (pr x) p)
  have jr : Integrable (fun x => r x-1) μ := ir.sub (integrable_const 1)
  have jl : Integrable (fun x => 2*l x-(r x-1)) μ := (il.const_mul 2).sub jr
  simp only [Pi.sub_apply] at H
  rw [integral_sub jl (integrable_const _),
    integral_sub (il.const_mul 2) jr, integral_const_mul,
    integral_sub ir (integrable_const _), stationary, integral_sub (ie.div_const _) (integrable_const _),
    integral_div] at H
  simp only [integral_const,probReal_univ,one_smul,log_div ha.ne' hb.ne'] at H
  linarith [(div_le_one p).mpr trial]

end DiagonalNoise
#print axioms DiagonalNoise.chain
#print axioms DiagonalNoise.average
#print axioms DiagonalNoise.tangent
#print axioms DiagonalNoise.endpoint

namespace CycleNoise

theorem series {x : ℝ} (p : 0 ≤ x) (q : x < 1) (k : ℕ) :
    ∑ i ∈ range k, x^(i+4) ≤ x^4/(1-x) := by
  simp_rw [pow_add]
  rw [← sum_mul,le_div_iff₀ (by linarith : 0 < 1-x)]
  have H := geom_sum_mul x k
  calc
    _ = x^4 * (1-x^k) := by linear_combination -x^4 * H
    _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg p 4) (pow_nonneg p k)]

-- A noisy statistic s, with mean m in the plus state, under the symmetric mixture.
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem detect [IsProbabilityMeasure μ] {m v : ℝ}
    (j s : Ω → ℝ) (hv : 0 < v) (unit : ∀ x, (j x)^2 ≤ 1)
    (ih : Integrable (fun x => √(1+(j x)^2)) μ)
    (ij : Integrable (fun x => (j x)^2) μ)
    (is : Integrable (fun x => (s x)^2) μ)
    (im : Integrable (fun x => j x*s x) μ)
    (mean : (∫ x, j x*s x ∂μ) = m)
    (second : (∫ x, (s x)^2 ∂μ) ≤ v) :
    1 + (√2-1)*m^2/v ≤ ∫ x, √(1+(j x)^2) ∂μ := by
  have H := integral_mono (im.const_mul (2*m))
    ((ij.const_mul v).add (is.const_mul (m^2/v))) (fun x => by
      change 2*m*(j x*s x) ≤ v*(j x)^2 + m^2/v*(s x)^2
      field_simp
      nlinarith [sq_nonneg (v*j x-m*s x)])
  simp only [Pi.add_apply] at H
  rw [integral_const_mul,integral_add (ij.const_mul v) (is.const_mul _),
      integral_const_mul,integral_const_mul,mean] at H
  have bound := mul_le_mul_of_nonneg_left second (by positivity : 0 ≤ m^2/v)
  rw [div_mul_cancel₀ _ hv.ne'] at bound
  have J : m^2/v ≤ ∫ x, (j x)^2 ∂μ := by
    apply (div_le_iff₀ hv).mpr
    nlinarith
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : 0 ≤ √2-1 := by nlinarith [Real.sqrt_nonneg 2]
  have B := integral_mono ((integrable_const 1).add (ij.const_mul (√2-1))) ih
    (fun x => by
      change 1 + (√2-1)*(j x)^2 ≤ √(1+(j x)^2)
      have a : 0 ≤ 1 + (√2-1)*(j x)^2 := by positivity
      have b := Real.sq_sqrt (by positivity : 0 ≤ 1+(j x)^2)
      have c : (1 + (√2-1)*(j x)^2)^2 ≤ 1+(j x)^2 := by
        have h := mul_nonneg (sq_nonneg (√2-1)) (mul_nonneg (sq_nonneg (j x)) (sub_nonneg.mpr (unit x)))
        nlinarith [congrArg (fun y : ℝ => y*(j x)^2) sq]
      nlinarith [Real.sqrt_nonneg (1+(j x)^2)])
  simp only [Pi.add_apply] at B
  rw [integral_add (integrable_const _) (ij.const_mul _),integral_const_mul] at B
  simp only [integral_const,probReal_univ,one_smul] at B
  rw [mul_div_assoc]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left J he) _) B

end CycleNoise
#print axioms CycleNoise.series
#print axioms CycleNoise.detect