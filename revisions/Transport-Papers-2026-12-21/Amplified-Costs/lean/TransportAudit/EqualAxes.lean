import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for the interval at identity covariance. The enclosures of the
three scalar integrals are explicit hypotheses, checked by verify.py. -/
noncomputable section
namespace TransportAudit.EqualAxes
open Real

theorem tangent {B K d : ℝ} (hb : 0 < B) (h : K^2 ≤ B^2 + d) :
    K ≤ B + d/(2*B) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (K-B)]

/-- Bound on the last conditional cost before integrating the early noise. -/
theorem conditional {B K m h x z t : ℝ}
    (hb : 0 < B) (ht : t < 1) (hh : 0 ≤ h)
    (base : B^2 = x^2 + m^2) (value : K^2 = x^2 + h^2)
    (heat : h ≤ m*(√(1-t)+z^2/(2*√(1-t)))) :
    K ≤ B + m^2*(z^2-t+z^4/(4*(1-t)))/(2*B) := by
  have hp := sub_pos.mpr ht
  have hs := Real.sqrt_pos_of_pos hp
  have hi : (√(1-t)+z^2/(2*√(1-t)))^2 = 1-t+z^2+z^4/(4*(1-t)) := by
    conv_rhs =>
      arg 2
      rw [← Real.sq_sqrt hp.le]
    conv_rhs =>
      arg 1
      arg 1
      rw [← Real.sq_sqrt hp.le]
    field_simp
    ring
  apply tangent hb
  have h2 := pow_le_pow_left₀ hh heat 2
  rw [mul_pow, hi] at h2
  rw [value, base]
  linarith

def shift (M N Q : ℝ) :=
  (1/24)*(1/M-N)+3*(1/24)^2*Q/(4*(1-1/24)*M^4)

def bound (M N Q q : ℝ) := M + q/2 * shift M N Q

theorem rational {M N Q q : ℝ}
    (ml : 120003/100000 ≤ M) (mh : M ≤ 120006/100000)
    (nl : 92268/100000 ≤ N) (ql : 3/5 ≤ q) (qh : Q ≤ 2577/1000) :
    bound M N Q q < 119945/100000 := by
  have pm : 0 < M := lt_of_lt_of_le (by norm_num) ml
  have b : shift M N Q ≤ shift (120003/100000) (92268/100000) (2577/1000) := by
    unfold shift
    gcongr
  have bn : shift (120003/100000) (92268/100000) (2577/1000) < 0 := by
    norm_num [shift]
  have u := mul_le_mul_of_nonpos_right
    (div_le_div_of_nonneg_right ql (by norm_num : (0 : ℝ) ≤ 2)) (b.trans bn.le)
  unfold bound
  calc
    _ ≤ 120006/100000 + (3/5)/2 * shift (120003/100000) (92268/100000) (2577/1000) :=
      add_le_add mh (u.trans (mul_le_mul_of_nonneg_left b (by norm_num)))
    _ < _ := by norm_num [shift]

theorem endpoints {M N Q q price : ℝ}
    (ml : 120003/100000 ≤ M) (mh : M ≤ 120006/100000)
    (nl : 92268/100000 ≤ N) (ql : 3/5 ≤ q) (qh : Q ≤ 2577/1000)
    (h : price ≤ bound M N Q q) :
    price < 2399/2000 ∧ (2399:ℝ)/2000 < 6/5 ∧ 6/5 < M := by
  have u := h.trans_lt (rational ml mh nl ql qh)
  constructor
  · linarith
  constructor
  · norm_num
  · linarith

end TransportAudit.EqualAxes
