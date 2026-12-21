import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Basic series for the record-location quotients.
Stride one gives all positive integers, stride two the odd ones. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

def v (h n : ℕ) : ℝ := h * (n : ℝ) + 1
def g (h : ℕ) (s : ℝ) (n : ℕ) : ℝ := exp (-s * (v h n)^2)
def f (h : ℕ) (s : ℝ) (n : ℕ) : ℝ := g h s n / (v h n)^2
def T (h : ℕ) (s : ℝ) := ∑' n, g h s n
def S (h : ℕ) (s : ℝ) := ∑' n, f h s n
def L₁ (x : ℝ) := x * T 2 (x/2) / S 2 (x/2)
def L₂ (x : ℝ) := x * T 1 x / S 1 x

variable {h n : ℕ} {s : ℝ}

theorem one_le_v (h n : ℕ) : 1 ≤ v h n := by
  unfold v
  exact le_add_of_nonneg_left (by positivity)

theorem vpos (h n : ℕ) : 0 < v h n := lt_of_lt_of_le zero_lt_one (one_le_v h n)

theorem vge (hh : 1 ≤ h) (n : ℕ) : (n : ℝ) + 1 ≤ v h n := by
  unfold v
  exact add_le_add_left (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hh)) _

theorem gpos (h : ℕ) (s : ℝ) (n : ℕ) : 0 < g h s n := exp_pos _

theorem fpos (h : ℕ) (s : ℝ) (n : ℕ) : 0 < f h s n :=
  div_pos (gpos h s n) (pow_pos (vpos h n) _)

theorem f_le_g (h : ℕ) (s : ℝ) (n : ℕ) : f h s n ≤ g h s n :=
  div_le_self (gpos h s n).le (one_le_pow₀ (one_le_v h n))

theorem g_zero (h : ℕ) (s : ℝ) : g h s 0 = exp (-s) := by simp [g,v]
theorem f_zero (h : ℕ) (s : ℝ) : f h s 0 = exp (-s) := by simp [f,g_zero,v]

theorem g_anti (h n : ℕ) {x y : ℝ} (hxy : x ≤ y) : g h y n ≤ g h x n := by
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hxy) (sq_nonneg _))

theorem geom_bound (hs : 0 ≤ s) (h n i : ℕ) :
    g h s (n + i) ≤ g h s i * exp (-s * ((h:ℝ)^2 + 2*h*v h i)) ^ n := by
  unfold g
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have hi : v h (n+i) = h * (n:ℝ) + v h i := by simp [v]; ring
  rw [hi]
  have hc : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  nlinarith only [mul_nonneg hs (mul_nonneg (sq_nonneg (h:ℝ)) (sub_nonneg.mpr hc))]

theorem geom_sum (hh : 1 ≤ h) (hs : 0 < s) (i : ℕ) :
    HasSum (fun n : ℕ => g h s i * exp (-s * ((h:ℝ)^2 + 2*h*v h i)) ^ n)
      (g h s i / (1 - exp (-s * ((h:ℝ)^2 + 2*h*v h i)))) := by
  have hp := vpos h i
  have ha : 0 < (h:ℝ) := by exact_mod_cast hh
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (by positivity)))).mul_left _

theorem g_sum (hh : 1 ≤ h) (hs : 0 < s) : Summable (g h s) :=
  .of_nonneg_of_le (fun _ => (gpos _ _ _).le) (fun n => geom_bound hs.le h n 0)
     (geom_sum hh hs 0).summable

theorem f_bound (hh : 1 ≤ h) (hs : 0 ≤ s) (n : ℕ) :
    f h s n ≤ 1 / ((n:ℝ)+1)^2 := by
  have hg : g h s n ≤ 1 := by simpa [g] using (g_anti h n hs)
  exact div_le_div₀ (by norm_num) hg (by positivity) (by gcongr; exact vge hh n)

theorem basel : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^2) (π^2/6) := by
  simpa using (hasSum_nat_add_iff' (f := fun n : ℕ => 1/(n:ℝ)^2) 1).2 hasSum_zeta_two

theorem f_sum (hh : 1 ≤ h) (hs : 0 ≤ s) : Summable (f h s) :=
  .of_nonneg_of_le (fun _ => (fpos _ _ _).le) (f_bound hh hs) basel.summable

theorem Spos (hh : 1 ≤ h) (hs : 0 ≤ s) : 0 < S h s :=
  (f_sum hh hs).tsum_pos (fun _ => (fpos _ _ _).le) 0 (fpos _ _ _)

theorem Tpos (hh : 1 ≤ h) (hs : 0 < s) : 0 < T h s :=
  (g_sum hh hs).tsum_pos (fun _ => (gpos _ _ _).le) 0 (gpos _ _ _)

theorem SleT (hh : 1 ≤ h) (hs : 0 < s) : S h s ≤ T h s :=
  (f_sum hh hs.le).tsum_le_tsum (f_le_g _ _) (g_sum hh hs)

end TransportAudit.Theta
