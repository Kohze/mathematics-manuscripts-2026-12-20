import TransportAudit.Cumulants

noncomputable section
namespace TransportAudit.Dyadic
open IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! The two non-concentration cases are distinguished by a strict
comparison of the middle term with the geometric mean of the outside terms. -/

lemma noConstant {x y z w u : K} (h : GaussianEq x y z w u)
    (ht : ‖(2:K)‖ < 1) (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1) : False := by
  have x0 := norm_pos_iff.mpr h.total
  have s : ‖x^2*w‖ < ‖3*x*y*z‖ := by
    rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, normThree ht, hy, hz,
      one_mul, mul_one, mul_one]
    exact (mul_le_of_le_one_right (sq_nonneg _) hw).trans_lt
      (by nlinarith [mul_pos x0 (sub_pos.mpr hx)])
  have he : 3*x*y*z - x^2*w = 2*y^3 := by linear_combination -h.cubic
  have eq := congrArg (fun a : K => ‖a‖) he
  rw [largeMinus s, norm_mul, norm_mul, norm_mul, normThree ht, hy, hz, norm_mul,
      norm_pow, hy, one_pow, mul_one, one_mul, mul_one, mul_one] at eq
  have he' : 3*x^2*z^2 - x^3*u = 2*y^4 := by linear_combination -h.quartic
  have sh : ‖3*x^2*z^2 - x^3*u‖ < ‖x‖ := by
    apply subStrict
    · rw [norm_mul, norm_mul, normThree ht, norm_pow, norm_pow, hz, one_pow, one_mul,
        mul_one]
      nlinarith [mul_pos x0 (sub_pos.mpr hx)]
    · rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_right (by positivity) hu).trans_lt ?_
      nlinarith [mul_pos x0 (sub_pos.mpr hx), mul_pos (sq_pos_of_pos x0) (sub_pos.mpr hx)]
  rw [he', norm_mul, norm_pow, hy, one_pow, mul_one] at sh
  exact sh.ne eq.symm

lemma middleSmall {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 ≤ z) {q : ℝ} (hq : 0 < q) (hzq : z ≤ q) (hzy : z < y) :
    x*y*z < max (x^2) (q*y^3) := by
  have hmax := le_max_left (x^2) (q*y^3)
  have hmax' := le_max_right (x^2) (q*y^3)
  have h2 : z*z < q*y := by
    exact (mul_le_mul_of_nonneg_right hzq hz).trans_lt (by gcongr)
  have t : (x*y*z)^2 < x^2*(q*y^3) := by
    calc
      _ = (x*y)^2 * (z*z) := by ring
      _ < (x*y)^2 * (q*y) := by gcongr
      _ = _ := by ring
  have ht := mul_le_mul hmax hmax' (by positivity) (by positivity)
  rw [← sq] at ht
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (t.trans_le ht)

variable [CharZero K]

lemma noExceptional {x y z w u : K} (h : GaussianEq x y z w u)
    (ht : ‖(2:K)‖ < 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ ‖(2:K)‖)
    (hzy : ‖z‖ < ‖y‖) (hw : ‖w‖ = 1) (hu : ‖u‖ ≤ 1) : False := by
  have x0 := norm_pos_iff.mpr h.total
  have y0 := (norm_nonneg _).trans_lt hzy
  have tq : 0 < ‖(2:K)‖ := norm_pos_iff.mpr (by norm_num)
  have he : x^2*w + 2*y^3 = 3*x*y*z := by linear_combination h.cubic
  have hm : ‖x^2*w + 2*y^3‖ < max ‖x^2*w‖ ‖2*y^3‖ := by
    rw [he]
    simp only [norm_mul, norm_pow, normThree ht, hw, one_mul, mul_one]
    exact middleSmall x0 y0 (norm_nonneg _) tq hz hzy
  have eq := norm_eq_of_add_norm_lt_max hm
  simp only [norm_mul, norm_pow, hw, mul_one] at eq
  have xy : ‖x‖ < ‖y‖ := by
    apply (sq_lt_sq₀ x0.le y0.le).mp
    rw [eq, show ‖(2:K)‖*‖y‖^3 = ‖y‖^2 * (‖(2:K)‖*‖y‖) by ring]
    exact mul_lt_of_lt_one_right (by positivity)
      ((mul_le_of_le_one_right tq.le hy).trans_lt ht)
  have zz : ‖z‖^2 < ‖y‖ := by
    rw [sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hzy.trans_le hy).le).trans_lt hzy
  have bad : ‖3*x^2*z^2-x^3*u‖ < ‖2*y^4‖ := by
    simp only [norm_mul, norm_pow]
    rw [show ‖(2:K)‖*‖y‖^4 = ‖x‖^2 * ‖y‖ by rw [eq]; ring]
    apply subStrict
    · simp only [norm_mul, norm_pow, normThree ht, one_mul]
      exact mul_lt_mul_of_pos_left zz (by positivity)
    · rw [norm_mul, norm_pow, pow_succ]
      exact (mul_le_of_le_one_right (by positivity) hu).trans_lt
        (mul_lt_mul_of_pos_left xy (by positivity))
  rw [show 3*x^2*z^2-x^3*u = 2*y^4 by linear_combination -h.quartic] at bad
  exact bad.false

end TransportAudit.Dyadic
