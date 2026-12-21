import «02_TorusTests»
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Finset
noncomputable section
namespace SignedZeros

open Filter Topology

theorem jensen {u v h k f e x : ℝ} (one : u = h - f)
    (two : v = k - e - 4*x) :
    2*u-v = (2*h-k) + 4*x - (2*f-e) := by linarith

theorem common (f e d : ℝ) :
    2*(f+d)-(e+2*d)=2*f-e := by ring

-- Scalar implication along a subsequence controlling the boundary integral.
theorem asymptotic {g b p : ℕ → ℝ} {a L C : ℝ}
    (h : ∀ n, g n = b n + 4*L - p n)
    (conv : Tendsto g atTop (𝓝 a))
    (arc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, -ε ≤ b n)
    (cost : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p n ≤ C+ε) :
    4*L-C ≤ a := by
  by_contra! hlt
  let δ := (4*L-C-a)/4
  have pos : 0 < δ := by dsimp [δ]; linarith
  have A := conv.eventually (gt_mem_nhds (show a < a+δ by linarith))
  obtain ⟨n,hn,hb,hp⟩ := (A.and ((arc δ pos).and (cost δ pos))).exists
  change g n < a+δ at hn
  dsimp [δ] at hn hb hp
  linarith [h n]

theorem physical {g L C η spacing m : ℝ} (gap : 4*L-C ≤ g)
    (charge : C ≤ (4-η)*L) (scale : m*spacing ≤ L)
    (pos : 0 ≤ η) (a : 0 < spacing) : η*m ≤ g/spacing := by
  rw [le_div_iff₀ a]
  nlinarith [mul_le_mul_of_nonneg_left scale pos]

-- In strip coordinates take x = exp(-pi*beta/(2*height)).
theorem strip {x : ℝ} (hx : 0 < x) (h : x < 1) :
    x ≤ log ((1+x)/(1-x)) := by
  have X : 0 < 1-x := by linarith
  have Y : 0 < 1+x := by linarith
  have B := log_le_sub_one_of_pos X
  have C := log_nonneg (show 1 ≤ 1+x by linarith)
  rw [log_div Y.ne' X.ne']
  linarith
end SignedZeros
#print axioms SignedZeros.jensen
#print axioms SignedZeros.common
#print axioms SignedZeros.asymptotic
#print axioms SignedZeros.physical
#print axioms SignedZeros.strip