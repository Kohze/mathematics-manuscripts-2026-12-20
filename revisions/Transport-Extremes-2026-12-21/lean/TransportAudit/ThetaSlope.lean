import TransportAudit.ThetaDerivative

/-! Monotonicity of q T(q) / S(q) from a discrete Gaussian telescoping bound. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {h : ℕ} {s : ℝ}

def e2 (h : ℕ) (s : ℝ) (n : ℕ) := (v h n)^2 * g h s n
def E2 (h : ℕ) (s : ℝ) := ∑' n, e2 h s n
def nterm (h : ℕ) (s : ℝ) (n : ℕ) := (n:ℝ) * g h s n

theorem e2sum (hh : 1 ≤ h) (hs : 0 < s) : Summable (e2 h s) := by
  apply Summable.of_nonneg_of_le _ _ ((g_sum hh (half_pos hs)).mul_left (2/s))
  · intro n
    exact mul_nonneg (sq_nonneg _) (gpos _ _ _).le
  intro n
  have hc : (v h n)^2 ≤ 2/s * exp (s/2 * (v h n)^2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith [add_one_le_exp (s/2 * (v h n)^2)]
  unfold e2 g
  apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [mul_assoc, ← exp_add, show s/2 * v h n ^ 2 + -s * v h n ^ 2 =
    -(s/2) * v h n ^ 2 by ring]

theorem nsum (hh : 1 ≤ h) (hs : 0 < s) : Summable (nterm h s) := by
  apply Summable.of_nonneg_of_le _ _ (e2sum hh hs)
  · intro n
    exact mul_nonneg (by positivity) (gpos _ _ _).le
  intro n
  apply mul_le_mul_of_nonneg_right _ (gpos _ _ _).le
  nlinarith [vge hh n, one_le_v h n]

theorem hasDerivT (hh : 1 ≤ h) (hs : 0 < s) : HasDerivAt (T h) (-E2 h s) s := by
  have ha : s ∈ Ioi (s/2) := mem_Ioi.mpr (by linarith)
  unfold T E2
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => g h x n) (g' := fun n x => -e2 h x n)
    (e2sum hh (half_pos hs)) isOpen_Ioi (convex_Ioi (s/2)).isPreconnected
    ?_ ?_ ha (g_sum hh hs) ha
  · intro n x _
    unfold e2 g
    convert! (((hasDerivAt_id' x).neg.mul_const ((v h n)^2)).exp) using 1
    simp [mul_comm]
  · intro n x hx
    have hn : 0 ≤ e2 h x n := mul_nonneg (sq_nonneg _) (gpos _ _ _).le
    rw [norm_neg, norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (g_anti h n (mem_Ioi.mp hx).le) (sq_nonneg _)

theorem oneStep (hh : 1 ≤ h) (hs : 0 < s) (n : ℕ) :
    s * (e2 h s (n+1) - g h s (n+1)) + nterm h s (n+1) <
      nterm h s n + g h s n := by
  let x := s * (v h (n+1)^2 - v h n^2)
  have he : v h (n+1) = v h n + h := by simp [v]; ring_nf
  have ha : 0 < (h:ℝ) := by exact_mod_cast hh
  have hp : 0 < x := by
    unfold x
    rw [he]
    exact mul_pos hs (by nlinarith [vpos h n])
  have hj : s*(v h (n+1)^2-1) ≤ (n+1:ℝ)*x := by
    unfold x v
    push_cast
    nlinarith only [mul_nonneg hs.le (mul_nonneg (sq_nonneg (h:ℝ))
      (show 0 ≤ (n:ℝ)*((n:ℝ)+1) by positivity))]
  have hl := Real.add_one_lt_exp hp.ne'
  have hk : s*(v h (n+1)^2-1) + ((n:ℝ)+1) < ((n:ℝ)+1)*exp x := by
    nlinarith [mul_pos (show 0 < (n:ℝ)+1 by positivity) (sub_pos.mpr hl)]
  have heq : exp x * g h s (n+1) = g h s n := by
    unfold g
    rw [← exp_add]
    unfold x
    congr 1
    ring
  have hlt := mul_lt_mul_of_pos_right hk (gpos h s (n+1))
  rw [mul_assoc _ (exp x), heq] at hlt
  unfold e2 nterm
  push_cast
  linarith


theorem telescoping (hh : 1 ≤ h) (hs : 0 < s) :
    s * (E2 h s - T h s) < T h s := by
  let a := fun n => s * (e2 h s n - g h s n) + nterm h s n
  let b := fun n => nterm h s n + g h s n
  have ha : Summable a := (((e2sum hh hs).sub (g_sum hh hs)).mul_left s).add (nsum hh hs)
  have hb : Summable b := (nsum hh hs).add (g_sum hh hs)
  have hlt : (∑' n, a (n+1)) < ∑' n, b n :=
    ((summable_nat_add_iff 1).2 ha).tsum_lt_tsum
      (fun n => (oneStep hh hs n).le) (oneStep hh hs 0) hb
  have ha0 : a 0 = 0 := by simp [a, e2, nterm, v]
  have hae : (∑' n, a (n+1)) = ∑' n, a n := by
    conv => rhs; rw [ha.tsum_eq_zero_add, ha0, zero_add]
  rw [hae] at hlt
  unfold a b at hlt
  rw [Summable.tsum_add (((e2sum hh hs).sub (g_sum hh hs)).mul_left s) (nsum hh hs),
      tsum_mul_left, Summable.tsum_sub (e2sum hh hs) (g_sum hh hs),
      Summable.tsum_add (nsum hh hs) (g_sum hh hs)] at hlt
  unfold E2 T
  linarith

def quotient (h : ℕ) (s : ℝ) : ℝ := s * T h s / S h s

theorem qderiv (hh : 1 ≤ h) (hs : 0 < s) :
    HasDerivAt (quotient h)
      (((T h s - s*E2 h s)*S h s + s*T h s*T h s)/(S h s)^2) s := by
  convert! (((hasDerivAt_id' s).mul (hasDerivT hh hs)).div
    (hasDerivS hh hs) (Spos hh hs.le).ne') using 1
  simp only [Pi.mul_apply]
  ring

theorem posDeriv (hh : 1 ≤ h) (hs : 0 < s) :
    0 < deriv (quotient h) s := by
  rw [(qderiv hh hs).deriv]
  have hp := Spos hh hs.le
  apply div_pos _ (pow_pos hp _)
  have h1 := mul_lt_mul_of_pos_right (telescoping hh hs) hp
  have h2 := mul_le_mul_of_nonneg_left (SleT hh hs) (mul_pos hs (Tpos hh hs)).le
  linarith

theorem qStrict (hh : 1 ≤ h) : StrictMonoOn (quotient h) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hx => (qderiv hh (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  · exact fun _ hx => posDeriv hh (mem_Ioi.mp (interior_subset hx))

theorem L₂strict : StrictMonoOn L₂ (Ioi 0) := qStrict (by decide)
theorem L₁strict : StrictMonoOn L₁ (Ioi 0) := by
  intro x hx y hy hxy
  have hlt := qStrict (h:=2) (by decide) (mem_Ioi.mpr (half_pos hx))
    (mem_Ioi.mpr (half_pos hy)) (by linarith)
  have he : ∀ t, L₁ t = 2*quotient 2 (t/2) := by intro t; unfold L₁ quotient; ring
  rw [he x, he y]
  exact mul_lt_mul_of_pos_left hlt (by norm_num)

end TransportAudit.Theta
