import «02_TorusTests»
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Real Finset
noncomputable section
namespace ProductBarrier

def poly (a b c d e : ℕ) (x y : ℝ) :=
  a*(1/x)^4 + b*(1/x)^3*y + c*(1/x)^2*y^2 + d*(1/x)*y^3 + e*y^4

theorem force {a b c d e : ℕ} {x y u v : ℝ}
    (hx : 0 < x) (hv : 0 ≤ v) (hy : v ≤ y)
    (test : poly a b c d e x y ≤ 51600)
    (eval : 51600 < poly a b c d e u v) : u ≤ x := by
  by_contra! h
  have H := one_div_le_one_div_of_le hx h.le
  have U : 0 < u := hx.trans h
  have Y : 0 ≤ y := hv.trans hy
  have A : poly a b c d e u v ≤ poly a b c d e x y := by
    unfold poly
    gcongr
  linarith

theorem impossible (r : ℕ → ℝ) (pos : ∀ i, 0 < r i)
    (h1 : poly 38081 19668 11706 0 14546 (r 1) (r 2) ≤ 51600)
    (h2 : poly 20450 11696 3136 2384 10823 (r 2) (r 3) ≤ 51600)
    (h3 : poly 13986 8056 1322 2704 8664 (r 3) (r 4) ≤ 51600)
    (h4 : poly 10801 5808 680 2496 7334 (r 4) (r 5) ≤ 51600)
    (h5 : poly 8774 4528 398 2268 6342 (r 5) (r 6) ≤ 51600)
    (h6 : poly 7370 3708 280 2060 5575 (r 6) (r 7) ≤ 51600)
    (sparse : (r 1)^2 * (1 + 577/1000 * r 1 * r 2) ≤ 4*(516/1000)) :
    False := by
  have L7 : 0 ≤ r 7 := (pos 7).le
  have L6 : (614:ℝ)/1000 ≤ r 6 :=
    force (pos 6) (by norm_num : (0:ℝ) ≤ 0) L7 h6 (by norm_num [poly])
  have L5 : (680:ℝ)/1000 ≤ r 5 :=
    force (pos 5) (by norm_num : (0:ℝ) ≤ 614/1000) L6 h5 (by norm_num [poly])
  have L4 : (729:ℝ)/1000 ≤ r 4 :=
    force (pos 4) (by norm_num : (0:ℝ) ≤ 680/1000) L5 h4 (by norm_num [poly])
  have L3 : (794:ℝ)/1000 ≤ r 3 :=
    force (pos 3) (by norm_num : (0:ℝ) ≤ 729/1000) L4 h3 (by norm_num [poly])
  have L2 : (902:ℝ)/1000 ≤ r 2 :=
    force (pos 2) (by norm_num : (0:ℝ) ≤ 794/1000) L3 h2 (by norm_num [poly])
  have L1 : (1139:ℝ)/1000 ≤ r 1 :=
    force (pos 1) (by norm_num : (0:ℝ) ≤ 902/1000) L2 h1 (by norm_num [poly])
  have P := pos 1
  have Q := pos 2
  have H : ((1139:ℝ)/1000)^2 * (1 + 577/1000 * (1139/1000) * (902/1000)) ≤
      (r 1)^2 * (1 + 577/1000 * r 1 * r 2) := by
    gcongr
  norm_num at H sparse
  linarith

end ProductBarrier
#print axioms ProductBarrier.force
#print axioms ProductBarrier.impossible