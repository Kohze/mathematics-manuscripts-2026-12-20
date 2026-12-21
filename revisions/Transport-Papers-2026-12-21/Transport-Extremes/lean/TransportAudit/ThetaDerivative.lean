import TransportAudit.ThetaCore

/-! Continuity at the origin and Gaussian series differentiation. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {h : ℕ} {s : ℝ}

theorem continuousS (hh : 1 ≤ h) : ContinuousOn (S h) (Ici 0) := by
  refine continuousOn_tsum (f := fun n x => f h x n) ?_ basel.summable ?_
  · intro n
    unfold f g
    fun_prop
  · intro n x hx
    rw [norm_of_nonneg (fpos h x n).le]
    exact f_bound hh hx n

theorem hasDerivS (hh : 1 ≤ h) (hs : 0 < s) : HasDerivAt (S h) (-T h s) s := by
  have ha : s ∈ Ioi (s/2) := mem_Ioi.mpr (by linarith)
  unfold S T
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n x => f h x n) (g' := fun n x => -g h x n)
    (g_sum hh (half_pos hs)) isOpen_Ioi (convex_Ioi (s/2)).isPreconnected
    ?_ ?_ ha (f_sum hh hs.le) ha
  · intro n x _
    have hv := (vpos h n).ne'
    unfold f g
    convert! (((hasDerivAt_id' x).neg.mul_const ((v h n)^2)).exp.div_const ((v h n)^2)) using 1
    simp only [Pi.neg_apply]
    field_simp
  · intro n x hx
    rw [norm_neg, norm_of_nonneg (gpos _ _ _).le]
    exact g_anti h n (mem_Ioi.mp hx).le

theorem Sstart : S 1 0 = π^2/6 := by
  simpa [S, f, g, v] using basel.tsum_eq

theorem SoddStart : S 2 0 = π^2/8 := by
  have he : HasSum (fun n : ℕ => f 1 0 (2*n)) (S 2 0) := by
    convert! (f_sum (h := 2) (by decide) (le_refl (0:ℝ))).hasSum using 1
    funext n
    simp [f,g,v]
  have ho : HasSum (fun n : ℕ => f 1 0 (2*n+1)) (S 1 0 / 4) := by
    convert! ((f_sum (h := 1) (by decide) (le_refl (0:ℝ))).hasSum.div_const 4) using 1
    funext n
    have heq : v 1 (2*n+1) = 2*v 1 n := by simp [v]; ring
    simp only [f,g,heq,neg_zero,zero_mul,exp_zero,mul_pow]
    field_simp
    norm_num
  have hx := (HasSum.even_add_odd (f := f 1 0) he ho).tsum_eq
  change S 1 0 = _ at hx
  rw [Sstart] at hx
  linarith

end TransportAudit.Theta
