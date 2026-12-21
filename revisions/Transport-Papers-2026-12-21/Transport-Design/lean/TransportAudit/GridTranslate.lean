import TransportAudit.GridCubature

noncomputable section
namespace TransportAudit.Grid

variable {ι : Type} [DecidableEq ι] [Fintype ι] {b d : ℕ}

lemma near_site {w y : ι → ℝ} {μ R : ℝ} (hr : 0 < R)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hm : ∑ i, w i * (y i - μ)^2 ≤ R^2 / 4)
    {s : Finset ι} (hs : ∑ i ∈ sᶜ, w i < 1 / 4) :
    ∃ i ∈ s, |y i - μ| ≤ R := by
  by_contra! h
  have hp : (3:ℝ)/4 ≤ ∑ i ∈ s, w i := by
    linarith only [Finset.sum_add_sum_compl s w,hn,hs]
  have hx : (3:ℝ)/4 * R^2 ≤ R^2 / 4 := by
    refine le_trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) ?_
    rw [Finset.sum_mul]
    refine le_trans (b:=∑ i ∈ s, w i * (y i - μ)^2) ?_ ?_
    · apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact le_of_not_gt fun h' => (h i hi).not_ge (abs_le_of_sq_le_sq h'.le hr.le)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))).trans hm
  nlinarith [sq_pos_of_pos hr]

theorem translations (w : Weights ι d) (hw : ∀ i, Continuous (w i))
    (bound : ∀ x ∈ unit (Fin d), (active w x).card ≤ b+d)
    (hn : ∀ x ∈ unit (Fin d), ∀ i, 0 ≤ w i x)
    (hp : ∀ x ∈ unit (Fin d), ∑ i, w i x = 1)
    (y : ι → Fin d → ℝ) {R : ℝ} (hr : 0 < R)
    (hm : ∀ x ∈ unit (Fin d), ∀ l, ∑ i, w i x * (y i l - 3*R*(↑(b+d:ℕ))*x l)^2 ≤ R^2 / 4) :
    ∃ x ∈ unit (Fin d), (active w x).card ≤ b := by
  classical
  refine support_reduction w hw hn bound (ε:=1/4) (by norm_num) ?_
  intro s _ hs T hT hU hO l x hx y' hy hx0 hy1
  let p : Box d → ℝ := fun u => 3*R*(↑(b+d:ℕ))*u l
  have pc : ContinuousOn p T := (continuous_const.mul (continuous_apply l)).continuousOn
  have get (u : Box d) (hu : u ∈ T) : ∃ i ∈ s, |y i l - p u| ≤ R :=
    near_site (y:=fun i => y i l) (μ:=p u) hr (hn u (hU hu)) (hp u (hU hu))
      (hm u (hU hu) l) (hO hu).2
  obtain ⟨i0,_⟩ := get x hx
  let _ : Nonempty ι := ⟨i0⟩
  choose! g hg ge using get
  have ht (i : Fin ((b+d)+1)) : 3*R*(i.val:ℝ) ∈ Set.Icc (p x) (p y') := by
    unfold p
    rw [hx0,hy1,mul_zero,mul_one]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) (by positivity)⟩
  obtain ⟨i,j,u,v,hij,hu,hv,hu0,hv0,he⟩ := mark_twice hT hx hy pc _ ht hs g hg
  have h3 := (abs_le.mp (ge u hu)).2
  have h4 := (abs_le.mp (ge v hv)).1
  rw [he,hu0] at h3
  rw [hv0] at h4
  have hj : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  nlinarith only [h3,h4,mul_le_mul_of_nonneg_left hj hr.le,hr]

end TransportAudit.Grid
