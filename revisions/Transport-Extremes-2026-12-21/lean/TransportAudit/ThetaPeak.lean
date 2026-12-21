import TransportAudit.ThetaSharp

/-! Unique maximizers of the two infinite-series profiles and their ratio. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

def objective (h : ℕ) (r c s : ℝ) : ℝ := s^r * S h (c*s)
def profileOne (a u : ℝ) : ℝ := exp (a*u) * (4/π * S 2 (exp (2*u)/2))
def profileTwo (a u : ℝ) : ℝ := exp (a*u) * √(2 * S 1 (exp (2*u)))
def center (F : ℝ → ℝ) (a : ℝ) : ℝ := log (rt F a) / 2

variable {h : ℕ} {a s r c x : ℝ}

theorem objectiveDeriv (hh : 1 ≤ h) (hc : 0 < c) (hs : 0 < s) (r : ℝ) :
    HasDerivAt (objective h r c)
      (s^r / s * S h (c*s) * (r - quotient h (c*s))) s := by
  have he := (hasDerivS hh (mul_pos hc hs)).comp s ((hasDerivAt_id' s).const_mul c)
  have ht := (Spos hh (mul_pos hc hs).le).ne'
  convert! (Real.hasDerivAt_rpow_const (p:=r) (.inl hs.ne')).mul he using 1
  simp only [Function.comp_apply, quotient, rpow_sub_one hs.ne']
  rw [mul_assoc (s^r / s), mul_sub (S h (c*s)), mul_div_cancel₀ _ ht]
  field_simp
  ring

theorem objectiveMax (hh : 1 ≤ h) (hc : 0 < c) (hx : 0 < x)
    (he : quotient h (c*x) = r) (hs : 0 < s) (hne : s ≠ x) :
    objective h r c s < objective h r c x := by
  have hcont {t : ℝ} (ht : 0 < t) :=
    (objectiveDeriv hh hc ht r).continuousAt
  rcases lt_or_gt_of_ne hne with hl|hu
  · have hm : StrictMonoOn (objective h r c) (Ioc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc 0 x) (fun _ ht => (hcont ht.1).continuousWithinAt)
      rw [interior_Ioc]
      intro t ht
      rw [(objectiveDeriv hh hc ht.1 r).deriv]
      apply mul_pos (mul_pos (div_pos (rpow_pos_of_pos ht.1 _) ht.1)
        (Spos hh (mul_pos hc ht.1).le))
      apply sub_pos.mpr
      rw [← he]
      exact qStrict hh (mul_pos hc ht.1) (mul_pos hc hx) (mul_lt_mul_of_pos_left ht.2 hc)
    exact hm ⟨hs,hl.le⟩ ⟨hx,le_rfl⟩ hl
  · have hm : StrictAntiOn (objective h r c) (Ici x) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici x)
        (fun _ ht => (hcont (hx.trans_le ht)).continuousWithinAt)
      rw [interior_Ici]
      intro t ht
      have hp := hx.trans (mem_Ioi.mp ht)
      rw [(objectiveDeriv hh hc hp r).deriv]
      apply mul_neg_of_pos_of_neg (mul_pos (div_pos (rpow_pos_of_pos hp _) hp)
        (Spos hh (mul_pos hc hp).le))
      apply sub_neg.mpr
      rw [← he]
      exact qStrict hh (mul_pos hc hx) (mul_pos hc hp) (mul_lt_mul_of_pos_left ht hc)
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu

theorem centerExp {F : ℝ → ℝ} (h : LevelFunction F) (ha : 0 < a) :
    exp (2*center F a) = rt F a := by
  unfold center
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (rootSpec h ha).1]

theorem objectiveOne (a u : ℝ) :
    profileOne a u = 4/π * objective 2 (a/2) (1/2) (exp (2*u)) := by
  unfold objective profileOne
  rw [← exp_mul, show 2*u*(a/2) = a*u by ring, show 1/2*exp (2*u) = exp (2*u)/2 by ring]
  ring

theorem objectiveTwo (a u : ℝ) :
    profileTwo a u ^ 2 = 2 * objective 1 a 1 (exp (2*u)) := by
  unfold objective profileTwo
  rw [mul_pow, sq_sqrt (mul_pos (by norm_num) (Spos (by decide) (exp_pos (2*u)).le)).le,
    ← exp_mul, one_mul, sq, ← exp_add, show 2*u*a = a*u+a*u by ring]
  ring

theorem peakOne (ha : 0 < a) {u : ℝ} (hu : u ≠ center L₁ a) :
    profileOne a u < profileOne a (center L₁ a) := by
  rw [objectiveOne, objectiveOne]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have he : quotient 2 (1/2*exp (2*center L₁ a)) = a/2 := by
    rw [centerExp oddLevel ha]
    have h := (rootSpec oddLevel ha).2
    have key : ∀ t, quotient 2 (1/2*t) = L₁ t / 2 := by
      intro t
      unfold L₁ quotient
      rw [show 1/2*t = t/2 by ring]
      ring
    rw [key, h]
  exact objectiveMax (by decide) (by norm_num) (exp_pos _) he (exp_pos _)
    (fun h => hu (by linarith [exp_injective h]))

theorem peakTwo (ha : 0 < a) {u : ℝ} (hu : u ≠ center L₂ a) :
    profileTwo a u < profileTwo a (center L₂ a) := by
  have he : quotient 1 (1 * exp (2*center L₂ a)) = a := by
    rw [one_mul, centerExp fullLevel ha]
    exact (rootSpec fullLevel ha).2
  have ht : profileTwo a u ^ 2 < profileTwo a (center L₂ a) ^ 2 := by
    rw [objectiveTwo, objectiveTwo]
    exact mul_lt_mul_of_pos_left (objectiveMax (by decide) (by norm_num) (exp_pos _) he
      (exp_pos _) (fun h => hu (by linarith [exp_injective h]))) (by norm_num)
  have hp : 0 ≤ profileTwo a (center L₂ a) := by unfold profileTwo; positivity
  nlinarith [sq_nonneg (profileTwo a u - profileTwo a (center L₂ a))]

theorem peakRatio (ha : 0 < a) :
    1 < exp (2*(center L₁ a - center L₂ a)) ∧ exp (2*(center L₁ a - center L₂ a)) < 9/8 := by
  rw [mul_sub, exp_sub, centerExp oddLevel ha, centerExp fullLevel ha]
  exact recordRatio ha


def ratio (a : ℝ) : ℝ := exp (2*(center L₁ a - center L₂ a))

theorem ratio_eq (ha : 0 < a) : ratio a = rt L₁ a / rt L₂ a := by
  unfold ratio
  rw [mul_sub, exp_sub, centerExp oddLevel ha, centerExp fullLevel ha]

theorem fixedCodimension :
    Tendsto (fun n : ℕ => ratio (1 / (n:ℝ))) atTop (𝓝 (9/8)) := by
  have ht := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply (upperSharp.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, one_div, ratio_eq (show 0 < (n:ℝ)⁻¹ by positivity)]

theorem fixedDimension :
    Tendsto (fun n : ℕ => ratio (n:ℝ)) atTop (𝓝 1) := by
  apply (lowerSharp.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (ratio_eq (show 0 < (n:ℝ) by positivity)).symm

end TransportAudit.Theta
