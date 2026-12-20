import PosteriorGaussian
import Mathlib.Analysis.PSeries
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] (T : Mixing S)
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {D E : ℝ} {F H : S → ℝ → ℝ}

def opIter (T : Mixing S) (M : S → Measure ℝ) (G : ℝ → ℝ) (F : S → ℝ → ℝ) :
    ℕ → S → ℝ → ℝ
  | 0 => F
  | n+1 => stepOp T M G (opIter T M G F n)

theorem opIter_const (M : S → Measure ℝ) (G f : ℝ → ℝ) (n : ℕ) :
    opIter T M G (fun _ => f) n = iterOp T M G f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [opIter,ih,iterOp]

theorem opIter_right (M : S → Measure ℝ) (G : ℝ → ℝ) (F : S → ℝ → ℝ) (n : ℕ) :
    opIter T M G F (n+1) = opIter T M G (stepOp T M G F) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [opIter,ih];rfl

theorem dens_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable G μ) (hD : 0 ≤ D) (hf : ∀ y z, |f y - f z| ≤ D*|y-z|) (x : ℝ) :
    Integrable (fun z => f (x+G z)) μ := by
  have hv : LipschitzWith ⟨D,hD⟩ f :=
    LipschitzWith.of_dist_le_mul fun y z => by rw [Real.dist_eq,Real.dist_eq];exact hf _ _
  have hx := (integrable_const x).add hi
  apply ((integrable_const (μ:=μ) |f x|).add (hi.abs.const_mul D)).mono'
    (hv.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  change |f (x+G z)| ≤ |f x| + D*|G z|
  have h := hf (x+G z) x
  rw [add_sub_cancel_left] at h
  linarith [abs_sub_abs_le_abs_sub (f (x+G z)) (f x)]

theorem opIter_lip (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (n : ℕ) (i : S) (x y : ℝ) :
    |opIter T M G F n i x - opIter T M G F n i y| ≤ D*|x-y| := by
  induction n generalizing i x y with
  | zero => exact hf i x y
  | succ n ih =>
    rw [opIter,stepOp,stepOp]
    apply sup_act
    intro j
    rw [← integral_sub (dens_integrable (hi j) hD (ih j) x)
      (dens_integrable (hi j) hD (ih j) y),← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ:=M j) (C:=D*|x-y|)
      (f:=fun z => opIter T M G F n j (x+G z) - opIter T M G F n j (y+G z))
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        simpa using ih j (x+G z) (y+G z))

theorem opIter_sub (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (hh : ∀ j y z, |H j y - H j z| ≤ E*|y-z|)
    (n : ℕ) (i : S) (x : ℝ) :
    opIter T M G (fun j y => F j y - H j y) n i x =
      opIter T M G F n i x - opIter T M G H n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    simp only [opIter,stepOp,Mixing.act,ih,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_sub (dens_integrable (hi j) hD (opIter_lip T hi hD hf n j) x)
      (dens_integrable (hi j) hE (opIter_lip T hi hE hh n j) x),mul_sub]

theorem opIter_add (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (hh : ∀ j y z, |H j y - H j z| ≤ E*|y-z|)
    (n : ℕ) (i : S) (x : ℝ) :
    opIter T M G (fun j y => F j y + H j y) n i x =
      opIter T M G F n i x + opIter T M G H n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    simp only [opIter,stepOp,Mixing.act,ih,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_add (dens_integrable (hi j) hD (opIter_lip T hi hD hf n j) x)
      (dens_integrable (hi j) hE (opIter_lip T hi hE hh n j) x),mul_add]

theorem opIter_smul (M : S → Measure ℝ) (G : ℝ → ℝ) (F : S → ℝ → ℝ)
    (a : ℝ) (n : ℕ) (i : S) (x : ℝ) :
    opIter T M G (fun j y => a * F j y) n i x = a * opIter T M G F n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    simp only [opIter,stepOp,Mixing.act,ih,integral_const_mul,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem opIter_sup (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (hh : ∀ j y z, |H j y - H j z| ≤ E*|y-z|)
    {B : ℝ} (hb : ∀ j y, |F j y - H j y| ≤ B) (n : ℕ) (i : S) (x : ℝ) :
    |opIter T M G F n i x - opIter T M G H n i x| ≤ B := by
  induction n generalizing i x with
  | zero => exact hb i x
  | succ n ih =>
    rw [opIter,opIter,stepOp,stepOp]
    apply sup_act
    intro j
    rw [← integral_sub (dens_integrable (hi j) hD (opIter_lip T hi hD hf n j) x)
      (dens_integrable (hi j) hE (opIter_lip T hi hE hh n j) x),← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ:=M j) (C:=B)
      (f:=fun z => opIter T M G F n j (x+G z) - opIter T M G H n j (x+G z))
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact ih j _)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] (T : Mixing S)
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {D E : ℝ} {F H : S → ℝ → ℝ}

def densWalk (F : S → ℝ → ℝ) (k : ℕ) (i : S) (x : ℝ) :=
  T.walk (fun j => F j x) k i

theorem densWalk_sub (F : S → ℝ → ℝ) (k : ℕ) (i : S) (x y : ℝ) :
    densWalk T F k i x - densWalk T F k i y =
      T.walk (fun j => F j x - F j y) k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    unfold densWalk at *
    simp only [Mixing.walk,Mixing.act,← ih,mul_sub,sum_sub_distrib]

theorem densWalk_lip (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|)
    (k : ℕ) (i : S) (x y : ℝ) :
    |densWalk T F k i x - densWalk T F k i y| ≤ D*|x-y| := by
  induction k generalizing i with
  | zero => exact hf i x y
  | succ k ih =>
    unfold densWalk at *
    rw [Mixing.walk,Mixing.walk]
    exact sup_act T ih i

theorem dens_walk_iter (f : S → ℝ) (k r : ℕ) :
    T.walk f (k+r) = T.walk (T.walk f k) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc,Mixing.walk,ih,Mixing.walk]

theorem dens_walk_anchor (f : S → ℝ) {b : ℝ} (hb : ∀ j, |f j| ≤ b)
    (k r : ℕ) (i j : S) :
    |T.walk f k j - T.walk f (k+r) i| ≤ T.rate^k * (2*b) := by
  rw [dens_walk_iter]
  induction r generalizing i with
  | zero => exact T.walk_bound hb k j i
  | succ r ih =>
    have h : T.act (fun _ => T.walk f k j) i = T.walk f k j := by
      rw [Mixing.act,← sum_mul,T.prob,one_mul]
    rw [Mixing.walk]
    exact h ▸ (sup_act T (X:=fun _ => T.walk f k j)
      (Y:=T.walk (T.walk f k) r) ih i)

theorem dens_averaged (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (w : S → ℝ)
    (n : ℕ) (i : S) (x : ℝ) :
    iterOp T M G (fun y => ∑ j, w j * F j y) n i x =
      ∑ j, w j * iterOp T M G (F j) n i x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    have hv (j l : S) : Integrable (fun z => iterOp T M G (F j) n l (x+G z)) (M l) := by
      have hl := opIter_lip T hi hD (F:=fun _ => F j) (fun _ => hf j) n l
      rw [opIter_const] at hl
      exact dens_integrable (hi l) hD hl x
    simp only [iterOp,stepOp,Mixing.act,ih,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ (fun j _ => (hv j l).const_mul (w j)),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,mul_left_comm]

theorem dens_independent (hi : ∀ j, Integrable G (M j)) (hD : 0 ≤ D)
    (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|) (k n : ℕ) (l i : S) (x : ℝ) :
    iterOp T M G (densWalk T F k l) n i x =
      T.walk (fun j => iterOp T M G (F j) n i x) k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have h : densWalk T F (k+1) l = fun y => ∑ j, T.P l j * densWalk T F k j y := rfl
    rw [h,dens_averaged T hi hD (densWalk_lip T hf k)]
    simp only [ih,Mixing.walk,Mixing.act]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal

variable {S : Type*} [Fintype S] (T : Mixing S)
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {D E : ℝ} {F H : S → ℝ → ℝ}

/-- At a split into r observed and k unobserved increments, subtract the same
    independent terminal-state average at every current state. -/
def densGap (F : S → ℝ → ℝ) (i : S) (k r : ℕ) (j : S) (y : ℝ) :=
  densWalk T F k j y - densWalk T F (k+r) i y

theorem densGap_lip (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|)
    (i : S) (k r : ℕ) (j : S) (y z : ℝ) :
    |densGap T F i k r j y - densGap T F i k r j z| ≤
      T.rate^k * (2*D) * |y-z| := by
  unfold densGap
  rw [sub_sub_sub_comm,densWalk_sub,densWalk_sub,mul_assoc,mul_assoc]
  exact dens_walk_anchor T (fun j => F j y - F j z) (fun j => hf j y z) k r i j

theorem densGap_step (hi : ∀ j, Integrable G (M j)) {B : ℝ} (hb : ∀ j, (∫ z, |G z| ∂M j) ≤ B)
    (hD : 0 ≤ D) (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|)
    (i : S) (k r : ℕ) (j : S) (x : ℝ) :
    |stepOp T M G (densGap T F i k (r+1)) j x - densGap T F i (k+1) r j x| ≤
      T.rate^k * (2*D) * B := by
  have he : densGap T F i (k+1) r j x =
      T.act (fun l => densGap T F i k (r+1) l x) j := by
    unfold densGap densWalk
    rw [show k+1+r = k+(r+1) by omega,Mixing.walk]
    simp only [Mixing.act,mul_sub,sum_sub_distrib]
    rw [← sum_mul,T.prob,one_mul]
  rw [he,stepOp]
  apply sup_act
  intro l
  let H := densGap T F i k (r+1) l
  have hl := densGap_lip T hf i k (r+1) l
  have hn := mul_nonneg (pow_nonneg T.rate_nn k) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD)
  have he' : (∫ z, H x ∂M l) = H x := by simp
  have hh := norm_integral_le_of_norm_le ((hi l).abs.const_mul (T.rate^k*(2*D)))
    (f:=fun z => H (x+G z) - H x) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      simpa only [add_sub_cancel_left] using hl (x+G z) x)
  rw [integral_sub (dens_integrable (hi l) hn hl x) (integrable_const _),
    he',Real.norm_eq_abs,integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hb l) hn)

theorem densGap_bound (hi : ∀ j, Integrable G (M j)) {B : ℝ} (hb : ∀ j, (∫ z, |G z| ∂M j) ≤ B)
    (hD : 0 ≤ D) (hf : ∀ j y z, |F j y - F j z| ≤ D*|y-z|)
    (i : S) (x : ℝ) (k r : ℕ) :
    |opIter T M G (densGap T F i k r) r i x| ≤ (2*B/T.c)*D*T.rate^k := by
  have hc := T.pos
  have ht := T.rate_nn
  have hB := (integral_nonneg (μ:=M T.o) fun z => abs_nonneg (G z)).trans (hb T.o)
  induction r generalizing k with
  | zero =>
    simp only [opIter,densGap,Nat.add_zero,sub_self,abs_zero]
    positivity
  | succ r ih =>
    rw [opIter_right]
    have h₁ : 0 ≤ T.rate^k * (2*D) := by positivity
    have h₂ : 0 ≤ T.rate^(k+1) * (2*D) := by positivity
    have hs : ∀ j y z, |stepOp T M G (densGap T F i k (r+1)) j y -
        stepOp T M G (densGap T F i k (r+1)) j z| ≤ T.rate^k*(2*D)*|y-z| :=
      opIter_lip T hi h₁ (densGap_lip T hf i k (r+1)) 1
    have hu := opIter_sup T hi h₁ h₂ hs (densGap_lip T hf i (k+1) r)
      (densGap_step T hi hb hD hf i k r) r i x
    have htr (u v : ℝ) : |u| ≤ |u-v| + |v| := by linarith [abs_sub_abs_le_abs_sub u v]
    refine le_trans (htr _ _) ((add_le_add hu (ih (k+1))).trans_eq ?_)
    rw [pow_succ,Mixing.rate]
    field_simp
    ring

/-- Uniform decorrelation of the final state and an additive functional
    against a family of Lipschitz tests. -/
theorem op_decouple (M : S → Measure ℝ) [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {B : ℝ} (hi : ∀ j, Integrable G (M j)) (hb : ∀ j, (∫ z, |G z| ∂M j) ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i : S) (x : ℝ) (F : S → ℝ → ℝ) (D : ℝ),
      0 ≤ D → (∀ j y z, |F j y - F j z| ≤ D*|y-z|) →
      |opIter T M G F n i x - T.walk (fun j => iterOp T M G (F j) n i x) n i| ≤ C*D := by
  have hc := T.pos
  have hB := (integral_nonneg (μ:=M T.o) fun z => abs_nonneg (G z)).trans (hb T.o)
  refine ⟨2*B/T.c,by positivity,fun n i x F D hD hf => ?_⟩
  have h := densGap_bound T hi hb hD hf i x 0 n
  have he : densGap T F i 0 n = fun j y => F j y - densWalk T F n i y := by
    funext j y
    rw [densGap,Nat.zero_add]
    rfl
  rw [he,pow_zero,mul_one] at h
  rw [opIter_sub T hi hD hD hf (H:=fun _ => densWalk T F n i)
    (fun _ => densWalk_lip T hf n i),opIter_const,dens_independent T hi hD hf] at h
  exact h

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

theorem gauss_add (a : ℝ) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (n m : ℕ) (x : ℝ) :
    gauss a (gauss a f n) m x = gauss a f (n+m) x := by
  induction m generalizing x with
  | zero => rw [gauss_zero, Nat.add_zero]
  | succ m ih =>
    rw [gauss_step a (gauss_lip a hf n), ← Nat.add_assoc, gauss_step a hf]
    exact integral_congr_ae (ae_of_all _ fun z => ih (x+noise a z))

/-- The spatial increment of a smoothed test has a Lipschitz constant
    proportional to the increment and inversely proportional to the radius. -/
theorem twice_diff_lip {b : ℝ} (hb : b ≠ 0) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (x y z w : ℝ) :
    |(twiceHeat b f (z+x) - twiceHeat b f (z+y)) -
      (twiceHeat b f (w+x) - twiceHeat b f (w+y))| ≤
        (mass:ℝ) / |b| * |x-y| * |z-w| := by
  let F := fun t => twiceHeat b f (t+x) - twiceHeat b f (t+y)
  let G := fun t => first b f (t+x) - first b f (t+y)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have h (u : ℝ) := (twice hb hf (t+u)).comp t ((hasDerivAt_id' t).add_const u)
    simpa only [F,G,first,twiceHeat,Function.comp_def,mul_one] using! (h x).sub (h y)
  have hu (t : ℝ) : ‖G t‖ ≤ (mass:ℝ) / |b| * |x-y| := by
    have hl := (heat_lip (flux_lip hf b) b).dist_le_mul (t+x) (t+y)
    rw [Real.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,NNReal.coe_mul,
      NNReal.coe_one,mul_one] at hl
    unfold G first
    rw [Real.norm_eq_abs,← sub_div,abs_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hl (abs_nonneg _)
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hu t) (Set.mem_univ w) (Set.mem_univ z)
  simpa only [Real.norm_eq_abs,F] using h

theorem gauss_diff_lip (a : ℝ) (ha : a ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ n : ℕ, 1 ≤ n → ∀ x y z w : ℝ,
      |(gauss a f n (z+x) - gauss a f n (z+y)) - (gauss a f n (w+x) - gauss a f n (w+y))| ≤
        K / Real.sqrt (n:ℝ) * |x-y| * |z-w| := by
  refine ⟨(mass:ℝ) * √2 / |a|,by positivity,?_⟩
  intro f hf n hn x y z w
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : radius a n ≠ 0 := mul_ne_zero ha (by positivity)
  have he : (mass:ℝ) / |radius a n| = (mass:ℝ) * √2 / |a| / √(n:ℝ) := by
    rw [radius,abs_mul,abs_of_nonneg (sqrt_nonneg _),Real.sqrt_div hn'.le,
      ← mul_div_assoc,div_div_eq_mul_div,div_div]
  rw [show gauss a f n = twiceHeat (radius a n) f from funext (avg_normal a n hf),← he]
  exact twice_diff_lip hb hf x y z w

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

variable {f g : ℝ → ℝ} (d : MatchPair T M G a)

def residual (d : MatchPair T M G a) (f : ℝ → ℝ) (n : ℕ) (i : S) (x : ℝ) :=
  stepOp T M G (adjust d f n) i x - adjust d f (n+1) i x

def maxCharge (d : MatchPair T M G a) (i : S) := (mass:ℝ)^2*2/a^2*toll d i

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem adj_lip (hf : LipschitzWith 1 f) (n : ℕ) (i : S) :
    LipschitzWith 1 (adjust d f n i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h (z : ℝ) : |gauss a f n (x+z) - gauss a f n (y+z)| ≤ |x-y| := by
    simpa [Real.dist_eq] using (gauss_lip a hf n).dist_le_mul (x+z) (y+z)
  obtain ⟨hl,hu⟩ := abs_le.mp (h (d.u i+d.r i))
  obtain ⟨gl,gu⟩ := abs_le.mp (h (d.u i-d.r i))
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  unfold adjust
  apply abs_le.mpr
  constructor <;> linarith

theorem step_lip_one (T : Mixing S) (hi : ∀ i, Integrable G (M i)) {F : S → ℝ → ℝ}
    (hf : ∀ j, LipschitzWith 1 (F j)) (i : S) :
    LipschitzWith 1 (stepOp T M G F i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine sup_act T (X:=fun j => ∫ z, F j (x+G z) ∂M j)
    (Y:=fun j => ∫ z, F j (y+G z) ∂M j) (fun j => ?_) i
  simpa only [add_zero,Real.dist_eq] using (shift_avg_lip (hi j) (hf j) 0).dist_le_mul x y

theorem residual_bound (ha : a ≠ 0) (hG : ∀ i, MemLp G 3 (M i))
    (hf : LipschitzWith 1 f) {n : ℕ} (hn : 1 ≤ n) (i : S) (x : ℝ) :
    |residual d f n i x| ≤ maxCharge d i / n := by
  have he : stepOp T M G (adjust d f n) i x =
      T.act (fun j => mixed (M j) G (d.u j) (d.r j) (gauss a f n) x) i := by
    apply congrArg (fun v => T.act v i)
    funext j
    have hh (t : ℝ) : Integrable (fun z => gauss a f n (x+G z+t)) (M j) :=
      composition (gauss_lip a hf n) (((integrable_const x).add
        ((hG j).integrable (by norm_num))).add (integrable_const t))
    unfold adjust mixed
    rw [integral_div,integral_add (hh _) (hh _)]
    simp only [add_assoc]
  rw [residual,he]
  exact d.gauss_error ha hG hf hn i x

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

variable {f g : ℝ → ℝ} (d : MatchPair T M G a)


theorem normal_translate (a : ℝ) (_hf : LipschitzWith 1 f) (n : ℕ) (x t : ℝ) :
    gauss a (fun z => f (z+t)) n x = gauss a f n (x+t) := by
  unfold gauss avg
  apply integral_congr_ae
  filter_upwards with z
  rw [add_right_comm]

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem gauss_adj (hf : LipschitzWith 1 f) (n t : ℕ) (j : S) (x : ℝ) :
    gauss a (adjust d f n j) t x = adjust d f (n+t) j x := by
  have hh (u : ℝ) : Integrable (fun z => gauss a f n (x+sumVar (noise a) t z+u)) (seqLaw std) :=
    composition (gauss_lip a hf n) (((integrable_const x).add
      (sum_int (normal_centered a).int₁ t)).add (integrable_const u))
  change (∫ z, adjust d f n j (x+sumVar (noise a) t z) ∂seqLaw std) = _
  unfold adjust
  rw [integral_div,integral_add (hh _) (hh _),← gauss_add a hf,← gauss_add a hf]
  rw [← normal_translate a (gauss_lip a hf n),← normal_translate a (gauss_lip a hf n) t x]
  rfl

theorem gauss_stepOp (T : Mixing S) (hi : ∀ i, Integrable G (M i)) {F : S → ℝ → ℝ}
    (hf : ∀ j, LipschitzWith 1 (F j)) (a : ℝ) (t : ℕ) (i : S) (x : ℝ) :
    gauss a (stepOp T M G F i) t x = stepOp T M G (fun j => gauss a (F j) t) i x := by
  let H := sumVar (noise a) t
  have hh : Integrable H (seqLaw std) := sum_int (normal_centered a).int₁ t
  change (∫ z, T.act (fun j => ∫ y, F j (x+H z+G y) ∂M j) i ∂seqLaw std) = _
  unfold stepOp Mixing.act
  rw [integral_finsetSum _ (fun j _ => (outer_int (hf j) hh (hi j) x).const_mul (T.P i j))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  congr 1
  have h : Integrable (fun q => F j (x+H q.1+G q.2)) ((seqLaw std).prod (M j)) :=
    composition (hf j) (((integrable_const x).add (hh.comp_fst _)).add ((hi j).comp_snd _))
  rw [integral_integral_swap h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∫ z, F j (x+H z+G y) ∂seqLaw std) = ∫ z, F j (x+G y+H z) ∂seqLaw std
  simp_rw [add_right_comm x (H _) (G y)]

theorem gauss_residual (hi : ∀ i, Integrable G (M i)) (hf : LipschitzWith 1 f)
    (n t : ℕ) (i : S) (x : ℝ) :
    gauss a (residual d f n i) t x = residual d f (n+t) i x := by
  have hh {g : ℝ → ℝ} (h : LipschitzWith 1 g) :
      Integrable (fun z => g (x+sumVar (noise a) t z)) (seqLaw std) :=
    composition h ((integrable_const x).add (sum_int (normal_centered a).int₁ t))
  have hs := step_lip_one T hi (adj_lip d hf n) i
  have he : gauss a (residual d f n i) t x =
      gauss a (stepOp T M G (adjust d f n) i) t x - gauss a (adjust d f (n+1) i) t x :=
    integral_sub (hh hs) (hh (adj_lip d hf (n+1) i))
  have hu (j : S) : gauss a (adjust d f n j) t = adjust d f (n+t) j :=
    funext (gauss_adj d hf n t j)
  rw [he,gauss_stepOp T hi (adj_lip d hf n),gauss_adj d hf,show n+1+t = n+t+1 by omega]
  simp_rw [hu]
  rfl

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint SequenceLaw

variable {S : Type*} [Fintype S] {T : Mixing S}
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ} (d : MatchPair T M G a)

theorem divided_residual (hi : ∀ i, Integrable G (M i)) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (m l : ℕ) (i : S) (x y D : ℝ) :
    residual d (fun z => (gauss a f m (x+z) - gauss a f m (y+z))/D) l i 0 =
      (residual d f (m+l) i x - residual d f (m+l) i y)/D := by
  let g := fun z => (gauss a f m (x+z) - gauss a f m (y+z))/D
  have hh (t : ℕ) (z : ℝ) : gauss a g t z =
      (gauss a f (m+t) (x+z) - gauss a f (m+t) (y+z))/D := by
    have hu (w : ℝ) : Integrable (fun r => gauss a f m (w+z+sumVar (noise a) t r))
        (seqLaw std) :=
      composition (gauss_lip a hf m) ((integrable_const _).add (sum_int (normal_centered a).int₁ t))
    rw [← gauss_add a hf m t (x+z), ← gauss_add a hf m t (y+z)]
    change (∫ r, g (z+sumVar (noise a) t r) ∂seqLaw std) =
      ((∫ r, gauss a f m (x+z+sumVar (noise a) t r) ∂seqLaw std) -
        (∫ r, gauss a f m (y+z+sumVar (noise a) t r) ∂seqLaw std))/D
    simp only [g,← add_assoc,integral_div,integral_sub (hu x) (hu y)]
  have he (t : ℕ) (j : S) (z : ℝ) : adjust d g t j z =
      (adjust d f (m+t) j (x+z) - adjust d f (m+t) j (y+z))/D := by
    unfold adjust
    rw [hh,hh]
    simp only [← add_assoc]
    ring
  have hs : stepOp T M G (adjust d g l) i 0 =
      (stepOp T M G (adjust d f (m+l)) i x - stepOp T M G (adjust d f (m+l)) i y)/D := by
    unfold stepOp Mixing.act
    rw [← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    have ht (w : ℝ) : Integrable (fun r => adjust d f (m+l) j (w+G r)) (M j) :=
      composition (adj_lip d hf _ j) ((integrable_const _).add (hi j))
    simp only [zero_add,he,integral_div,integral_sub (ht x) (ht y)]
    ring
  change residual d g l i 0 = _
  unfold residual
  rw [hs,he,add_zero,add_zero,← Nat.add_assoc]
  ring

theorem residual_base (hi : ∀ i, Integrable G (M i)) {f : ℝ → ℝ}
    (hf : LipschitzWith 1 f) (i : S) (x y : ℝ) :
    |residual d f 1 i x - residual d f 1 i y| ≤ 2*|x-y| := by
  have hl := (step_lip_one T hi (adj_lip d hf 1) i).dist_le_mul x y
  have hu := (adj_lip d hf (1+1) i).dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one,one_mul] at hl hu
  unfold residual
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add hl hu)

theorem split_cost {n m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    (hnm : n ≤ 4*m) (hnl : n ≤ 2*l) (hn : 1 ≤ n)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (r : ℝ) (hr : 0 ≤ r) :
    A / (l:ℝ) * (B / √(m:ℝ) * r) ≤ 4*A*B / ((n:ℝ) * √(n:ℝ)) * r := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : √(n:ℝ) ≤ 2 * √(m:ℝ) := by
    have hu : (n:ℝ) ≤ 4 * (m:ℝ) := by exact_mod_cast hnm
    have hh := Real.sqrt_le_sqrt hu
    rwa [Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num] at hh
  have hn'': (n:ℝ) ≤ 2 * (l:ℝ) := by exact_mod_cast hnl
  rw [← mul_assoc,div_mul_div_comm]
  apply mul_le_mul_of_nonneg_right _ hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hn'' hs (sqrt_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg ha hb)).trans_eq (by ring)

/-- Use half of the Gaussian steps to smooth a translated difference, then
    apply the local comparison bound with the remaining steps. -/
theorem residual_inc (ha : a ≠ 0) (hG : ∀ i, MemLp G 3 (M i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ n : ℕ, 1 ≤ n → ∀ i x y,
      |residual d f n i x - residual d f n i y| ≤
        (K / ((n:ℝ) * Real.sqrt n)) * |x-y| := by
  have hi (i : S) := (hG i).integrable (show (1:ℝ≥0∞) ≤ 3 by norm_num)
  obtain ⟨B,hB,hb⟩ := gauss_diff_lip a ha
  obtain ⟨A,hA⟩ := (Set.finite_range (maxCharge d)).bddAbove
  let K := max 2 (4 * |A| * (B+1))
  have hk : 2 ≤ K := le_max_left _ _
  refine ⟨K,lt_of_lt_of_le (by norm_num) hk,?_⟩
  intro f hf n hn i x y
  by_cases hn' : n = 1
  · subst n
    rw [Nat.cast_one,Real.sqrt_one,one_mul,div_one]
    exact (residual_base d hi hf i x y).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  by_cases hxy : x = y
  · subst y
    simp
  let m := n / 2
  let l := n - m
  have hm : 1 ≤ m := by unfold m; omega
  have hl : 1 ≤ l := by unfold l m; omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hxy' : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  let D := (B+1) / √(m:ℝ) * |x-y|
  have hD : 0 < D := by unfold D; positivity
  let g := fun z => (gauss a f m (x+z) - gauss a f m (y+z))/D
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    unfold g
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hD,
      div_le_iff₀ hD, mul_comm |z-w|,add_comm x z,add_comm y z,add_comm x w,add_comm y w]
    refine (hb f hf m hm x y z w).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (sqrt_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
  have he := residual_bound d ha hG hg hl i 0
  unfold g at he
  rw [divided_residual d hi hf,show m+l=n by unfold l m; omega,abs_div,abs_of_pos hD,
    div_le_iff₀ hD] at he
  have hu : maxCharge d i ≤ |A| := (hA (Set.mem_range_self i)).trans (le_abs_self _)
  refine he.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)) hD.le).trans ?_)
  refine (split_cost hm hl ?_ ?_ hn (abs_nonneg A) (add_nonneg hB zero_le_one)
    _ (abs_nonneg _)).trans ?_
  · unfold m; omega
  · unfold l m; omega
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _)

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

variable {f g : ℝ → ℝ} (d : MatchPair T M G a)


def rateCost (K : ℝ) (n : ℕ) := K / ((n:ℝ) * √(n:ℝ))

theorem rate_tail (K : ℝ) (hK : 0 < K) :
    ∃ k : ℕ, ∀ n : ℕ, ∑ i ∈ range n, rateCost K (i+k+1) ≤ 1/2 := by
  let c := fun j => rateCost K (j+1)
  have he : Summable (rateCost K) := by
    refine ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left K).congr ?_
    intro n
    dsimp [rateCost]
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add_of_nonneg (by positivity)
      (by norm_num) (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow,mul_one_div]
  have hs : Summable c := (summable_nat_add_iff 1).mpr he
  obtain ⟨k,hk⟩ := ((tendsto_sum_nat_add c).eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))).exists
  refine ⟨k,fun n => le_trans ?_ (le_of_lt hk)⟩
  have hh := (summable_nat_add_iff k).mpr hs
  exact hh.sum_le_tsum (range n) (fun i _ => by dsimp [c,rateCost]; positivity)

theorem unit_abs (hf : LipschitzWith 1 f) (x y : ℝ) :
    |f x - f y| ≤ 1*|x-y| := by
  simpa only [Real.dist_eq,NNReal.coe_one] using hf.dist_le_mul x y

theorem telescope_adjust (hi : ∀ i, Integrable G (M i)) (hf : LipschitzWith 1 f)
    (n k : ℕ) (i : S) (x : ℝ) :
    opIter T M G (adjust d f k) (n+1) i x =
    opIter T M G (residual d f k) n i x + opIter T M G (adjust d f (k+1)) n i x := by
  have hh := opIter_sub T hi (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (F:=stepOp T M G (adjust d f k)) (H:=adjust d f (k+1))
    (fun j => unit_abs (step_lip_one T hi (adj_lip d hf k) j))
    (fun j => unit_abs (adj_lip d hf (k+1) j)) n i x
  rw [opIter_right]
  exact ((sub_eq_iff_eq_add).mp hh.symm)

theorem drift_cost (a : ℝ) (hf : LipschitzWith 1 f) (n k : ℕ) (x : ℝ) :
    |gauss a f (n+k) x - gauss a f n x| ≤ k*firstCost a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := gauss_drift a hf (n+k) x 0
    rw [add_zero,abs_zero,zero_add] at h
    rw [Nat.cast_succ,← Nat.add_assoc]
    exact (abs_sub_le _ _ _).trans ((add_le_add h ih).trans (le_of_eq (by ring)))

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem end_cost (hf : LipschitzWith 1 f) (n k : ℕ) (i : S) (x : ℝ) :
    |adjust d f (n+k+1) i x - gauss a f n x| ≤ fee d i + k*firstCost a :=
  (abs_sub_le _ _ _).trans (add_le_add (adjust_cost d hf (n+k) i x) (drift_cost a hf n k x))

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

variable {f g : ℝ → ℝ} (d : MatchPair T M G a)


def Comparison (T : Mixing S) (M : S → Measure ℝ) (G : ℝ → ℝ) (a : ℝ) (n : ℕ) (W : ℝ) :=
  ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ i x,
    |iterOp T M G f n i x - gauss a f n x| ≤ W

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem Comparison.scale {W D : ℝ} {n : ℕ} (h : Comparison T M G a n W)
    (hD : 0 < D) (hf : ∀ x y, |f x-f y| ≤ D*|x-y|) (i : S) (x : ℝ) :
    |iterOp T M G f n i x - gauss a f n x| ≤ D*W := by
  let g := fun y => f y / D
  have hg : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hD,div_le_iff₀ hD,mul_comm]
    exact hf _ _
  have he : f = fun y => D * g y := funext fun y => (mul_div_cancel₀ _ hD.ne').symm
  have hs := opIter_smul T M G (fun _ => g) D n i x
  rw [opIter_const,opIter_const] at hs
  rw [he,hs,show gauss a (fun y => D*g y) n x = D * gauss a g n x from integral_const_mul _ _,
    ← mul_sub,abs_mul,abs_of_pos hD]
  exact mul_le_mul_of_nonneg_left (h g hg i x) hD.le

theorem walk_sup (T : Mixing S) {F : S → ℝ} {D : ℝ} (h : ∀ j, |F j| ≤ D)
    (n : ℕ) (i : S) : |T.walk F n i| ≤ D := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact T.act_bound ih i

def Separated (T : Mixing S) (M : S → Measure ℝ) (G : ℝ → ℝ) (C : ℝ) :=
  ∀ (n : ℕ) (i : S) (x : ℝ) (F : S → ℝ → ℝ) (D : ℝ),
    0 ≤ D → (∀ j y z, |F j y - F j z| ≤ D*|y-z|) →
    |opIter T M G F n i x - T.walk (fun j => iterOp T M G (F j) n i x) n i| ≤ C*D

theorem residual_past (ha : a ≠ 0) (hG : ∀ i, MemLp G 3 (M i))
    {C B K W : ℝ} (hc : Separated T M G C) (hb : ∀ i, maxCharge d i ≤ B)
    (hk : 0 < K) (hf : LipschitzWith 1 f) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ i x y, |residual d f m i x - residual d f m i y| ≤ rateCost K m * |x-y|)
    {n : ℕ} (h : Comparison T M G a n W) (i : S) (x : ℝ) :
    |opIter T M G (residual d f m) n i x| ≤
      (C+W)*rateCost K m + B/↑(m+n) := by
  have hd : 0 < rateCost K m := by have : 0 < m := hm;unfold rateCost;positivity
  have ht := hc n i x _ _ hd.le hl
  have hu (j : S) : |iterOp T M G (residual d f m j) n i x| ≤
      rateCost K m * W + B/↑(m+n) := by
    have h1 := h.scale hd (hl j) i x
    have h2 := residual_bound d ha hG hf (show 1 ≤ m+n by omega) j x
    rw [gauss_residual d (fun j => (hG j).integrable (by norm_num)) hf] at h1
    have h3 := h2.trans (div_le_div_of_nonneg_right (hb j) (Nat.cast_nonneg (m+n)))
    linarith [(abs_sub_abs_le_abs_sub _ _).trans h1]
  have hz := walk_sup T (F:=fun j => iterOp T M G (residual d f m j) n i x) hu n i
  linarith [abs_sub_abs_le_abs_sub (opIter T M G (residual d f m) n i x)
    (T.walk (fun j => iterOp T M G (residual d f m j) n i x) n i)]

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

variable {f g : ℝ → ℝ} (d : MatchPair T M G a)


def ChargeLip (d : MatchPair T M G a) (K : ℝ) :=
  ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∀ n : ℕ, 1 ≤ n → ∀ i x y,
    |residual d f n i x - residual d f n i y| ≤ rateCost K n * |x-y|

theorem sum_past (ha : a ≠ 0) (hG : ∀ i, MemLp G 3 (M i))
    {C B K W : ℝ} (hc : Separated T M G C) (hb : ∀ i, maxCharge d i ≤ B)
    (hk : 0 < K) (hl : ChargeLip d K) (hf : LipschitzWith 1 f)
    (n : ℕ) (h : ∀ j < n, Comparison T M G a j W) (k : ℕ) (i : S) (x : ℝ) :
    |opIter T M G (adjust d f (k+1)) n i x - adjust d f (n+k+1) i x| ≤
      (C+W) * (∑ j ∈ range n, rateCost K (j+k+1)) + n*(B/↑(n+k)) := by
  induction n generalizing k with
  | zero => simp [opIter]
  | succ n ih =>
    have hi (j : S) := (hG j).integrable (by norm_num)
    have h1 := residual_past d ha hG hc hb hk hf (Nat.succ_pos k)
      (hl f hf _ (Nat.succ_pos k)) (h n (Nat.lt_succ_self _)) i x
    have h2 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) (k+1)
    rw [show k+1+n = n+(k+1) by omega] at h1
    rw [telescope_adjust d hi hf,show n+1+k = n+(k+1) by omega,add_sub_assoc]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [sum_range_succ',Nat.cast_succ]
    have he (j : ℕ) : j+1+k+1 = j+(k+1)+1 := by omega
    simp_rw [he,Nat.zero_add]
    ring

theorem uniform_comp (ha : a ≠ 0) (hG : ∀ i, MemLp G 3 (M i))
    {C B K : ℝ} (hc : Separated T M G C) (hc0 : 0 ≤ C)
    (hb : ∀ i, maxCharge d i ≤ B) (hb0 : 0 ≤ B)
    (hk : 0 < K) (hl : ChargeLip d K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n, Comparison T M G a n W := by
  obtain ⟨k,ht⟩ := rate_tail K hk
  obtain ⟨A,hA⟩ := (Set.finite_range fun j => fee d j + k * firstCost a).bddAbove
  let U := |A|
  have hu (j : S) : fee d j + k * firstCost a ≤ U :=
    (hA (Set.mem_range_self j)).trans (le_abs_self A)
  have hu0 : 0 ≤ U := abs_nonneg _
  let W := C + 2*B + 4*U
  have hw : 0 ≤ W := by unfold W;positivity
  refine ⟨W,hw,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf i x
    have he (j : S) (y : ℝ) : |f y - adjust d f (k+1) j y| ≤ U := by
      have hh := end_cost d hf 0 k j y
      rw [zero_add,gauss_zero,abs_sub_comm] at hh
      exact hh.trans (hu j)
    have hi (j : S) := (hG j).integrable (by norm_num)
    have hx := opIter_sup T hi (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
      (F:=fun _ => f) (H:=adjust d f (k+1)) (fun _ => unit_abs hf)
      (fun j => unit_abs (adj_lip d hf (k+1) j)) he n i x
    rw [opIter_const] at hx
    have hy := sum_past d ha hG hc hb hk hl hf n ih k i x
    have hz := (end_cost d hf n k i x).trans (hu i)
    refine (abs_sub_le _ _ _).trans ((add_le_add hx
      ((abs_sub_le _ _ _).trans (add_le_add hy hz))).trans ?_)
    have hb' : (n:ℝ)*(B/↑(n+k)) ≤ B := by
      have hn : (n:ℝ) ≤ ↑(n+k) := by exact_mod_cast Nat.le_add_right n k
      by_cases h0 : n+k = 0
      · simpa [h0] using hb0
      exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ B/↑(n+k))).trans
        (mul_div_cancel₀ _ (by positivity : (↑(n+k):ℝ) ≠ 0)).le
    have hs := mul_le_mul_of_nonneg_left (ht n) (add_nonneg hc0 hw)
    unfold W at *
    linarith

end Irregular.Posterior
end
end
section
open MeasureTheory ProbabilityTheory Filter Real Finset
noncomputable section
namespace Irregular.Posterior
open scoped Classical ENNReal
open Heat Endpoint

variable {S : Type*} [Fintype S] {T : Mixing S} 
    {M : S → Measure ℝ} [∀ i, IsProbabilityMeasure (M i)]
    {G : ℝ → ℝ} {a : ℝ}

open SequenceLaw

theorem uniform_coupling (d : MatchPair T M G a) (ha : a ≠ 0) (hg : Measurable G)
    (hG : ∀ i, MemLp G 3 (M i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i,
      Coupled (blockLaw T M G n i) (normalLaw a n) C := by
  obtain ⟨R,hR⟩ := (Set.finite_range fun j => ∫ z, |G z| ∂M j).bddAbove
  obtain ⟨L,hL,hl⟩ := op_decouple T M (G:=G) (B:=R)
    (fun j => (hG j).integrable (by norm_num)) (fun j => hR (Set.mem_range_self j))
  obtain ⟨B,hB⟩ := (Set.finite_range (maxCharge d)).bddAbove
  obtain ⟨K,hK,hk⟩ := residual_inc d ha hG
  have hb (j : S) : maxCharge d j ≤ |B| := (hB (Set.mem_range_self j)).trans (le_abs_self B)
  obtain ⟨C,hC,h⟩ := uniform_comp d ha hG hl hL hb (abs_nonneg _) hK hk
  refine ⟨C,hC,fun n i => ?_⟩
  let P := blockLaw T M G n i
  let Q := normalLaw a n
  have : IsProbabilityMeasure P := block_probability T hg n i
  have : IsProbabilityMeasure Q := by unfold Q normalLaw;infer_instance
  have hi (j : S) := (hG j).integrable (by norm_num)
  have hp : Integrable id P := block_int T hg hi n i
  have hq : Integrable id Q := (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  obtain ⟨hJ,h₁,h₂,hI,he⟩ := Transport.transport hp hq
  refine ⟨_,hJ,h₁,h₂,hI,he.trans_le ?_⟩
  have hf := Transport.test_lip P Q
  have hx := block_evaluate T hg hi hf n i 0
  simp only [zero_add] at hx
  have hy : (∫ y, Transport.test P Q y ∂Q) = gauss a (Transport.test P Q) n 0 := by
    change (∫ y, Transport.test P Q y ∂normalLaw a n) = _
    rw [← normal_push,integral_map (sum_m (show Measurable (noise a) by unfold noise;fun_prop)
      n).aemeasurable hf.continuous.measurable.aestronglyMeasurable]
    simp [gauss,avg]
  rw [hy,show (∫ y, Transport.test P Q y ∂P) = _ from hx]
  exact (le_abs_self _).trans (h n _ hf i 0)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem constant_log_coupling (p : Equilibrium T) (θ : Measure (ℕ → S)) [IsProbabilityMeasure θ]
    (hp : transition T.P θ id id) (h0 : starts θ p) (L : ∀ i, Irregular.BandLaw (M i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ i, Coupled
      (blockLaw T M (fun x => log x - drift M p) n i)
      (normalLaw (√(asymVar M θ 0)) n) C := by
  obtain ⟨e⟩ := center_exists M L (drift M p)
  obtain ⟨d⟩ := log_matching p M θ hp h0 L e
  obtain ⟨_,_,hh⟩ := positive_variance θ p hp h0 L
  have ha := (Real.sqrt_pos.mpr (hh 0).2.2.2.2).ne'
  have hg (j : S) : MemLp e.G 3 (M j) :=
    MemLp.of_bound e.hm.aestronglyMeasurable e.B
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact e.hb _)
  obtain ⟨C,hC,h⟩ := uniform_coupling d ha e.hm hg
  refine ⟨C,hC,fun n i => ?_⟩
  rw [← block_equiv T e.hm (H:=fun x => log x - drift M p) (fun j => e.he j) n i]
  exact h n i

end Irregular.Posterior
end
end
#print axioms Irregular.Posterior.opIter_const
#print axioms Irregular.Posterior.opIter_right
#print axioms Irregular.Posterior.dens_integrable
#print axioms Irregular.Posterior.opIter_lip
#print axioms Irregular.Posterior.opIter_sub
#print axioms Irregular.Posterior.opIter_add
#print axioms Irregular.Posterior.opIter_smul
#print axioms Irregular.Posterior.opIter_sup
#print axioms Irregular.Posterior.densWalk_sub
#print axioms Irregular.Posterior.densWalk_lip
#print axioms Irregular.Posterior.dens_walk_iter
#print axioms Irregular.Posterior.dens_walk_anchor
#print axioms Irregular.Posterior.dens_averaged
#print axioms Irregular.Posterior.dens_independent
#print axioms Irregular.Posterior.densGap_lip
#print axioms Irregular.Posterior.densGap_step
#print axioms Irregular.Posterior.densGap_bound
#print axioms Irregular.Posterior.op_decouple
#print axioms Irregular.Posterior.gauss_add
#print axioms Irregular.Posterior.twice_diff_lip
#print axioms Irregular.Posterior.gauss_diff_lip
#print axioms Irregular.Posterior.adj_lip
#print axioms Irregular.Posterior.step_lip_one
#print axioms Irregular.Posterior.residual_bound
#print axioms Irregular.Posterior.normal_translate
#print axioms Irregular.Posterior.gauss_adj
#print axioms Irregular.Posterior.gauss_stepOp
#print axioms Irregular.Posterior.gauss_residual
#print axioms Irregular.Posterior.divided_residual
#print axioms Irregular.Posterior.residual_base
#print axioms Irregular.Posterior.split_cost
#print axioms Irregular.Posterior.residual_inc
#print axioms Irregular.Posterior.rate_tail
#print axioms Irregular.Posterior.unit_abs
#print axioms Irregular.Posterior.telescope_adjust
#print axioms Irregular.Posterior.drift_cost
#print axioms Irregular.Posterior.end_cost
#print axioms Irregular.Posterior.Comparison.scale
#print axioms Irregular.Posterior.walk_sup
#print axioms Irregular.Posterior.residual_past
#print axioms Irregular.Posterior.sum_past
#print axioms Irregular.Posterior.uniform_comp
#print axioms Irregular.Posterior.uniform_coupling
#print axioms Irregular.Posterior.constant_log_coupling
