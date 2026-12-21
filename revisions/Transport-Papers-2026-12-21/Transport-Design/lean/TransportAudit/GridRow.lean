import TransportAudit.GridMass

noncomputable section
namespace TransportAudit.Grid

variable {ι : Type} [DecidableEq ι] [Fintype ι] {a : ℕ}

def normSq (u : Fin a → ℝ) : ℝ := ∑ h, u h ^ 2

def project (u v : Fin a → ℝ) : ℝ := ∑ h, u h * v h

lemma normSq_nonneg (u : Fin a → ℝ) : 0 ≤ normSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coord_sq (u : Fin a → ℝ) (j : Fin a) : u j ^ 2 ≤ normSq u :=
  Finset.single_le_sum (f:=fun h => u h ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- Moment conditions in homogeneous coordinates, after centering and whitening. -/
structure Moments (w : ι → ℝ) (z : ι → Fin a → ℝ) (M : ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  prob : ∑ i, w i = 1
  iso : ∀ v, ∑ i, w i * (project v (z i))^2 = normSq v
  four : ∀ v, ∑ i, w i * (project v (z i))^4 ≤ M * (normSq v)^2

omit [DecidableEq ι] in
lemma trace_iso {z : ι → Fin a → ℝ} {w : ι → ℝ} {M : ℝ} (m : Moments w z M) :
    ∑ i, w i * normSq (z i) = (a : ℝ) := by
  have he (h : Fin a) : ∑ i, w i * z i h ^ 2 = 1 := by
    simpa [normSq,project,ite_pow] using m.iso (fun j => if h = j then 1 else 0)
  simp_rw [normSq,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [he]

lemma row_bound {D M ε : ℝ} {x z : ι → Fin a → ℝ} {w : ι → ℝ}
    (m : Moments w z M) (hd : 0 < D) (he : 0 ≤ ε) (hk : 8*M*ε ≤ 1) (ha : (a : ℝ) ≤ ε * D)
    {s : Finset ι} (hs : ∑ i ∈ sᶜ, w i ≤ ε)
    (hg : good s (fun i => normSq (z i)) D = good s (fun i => normSq (x i)) D)
    (p : Fin a) (v : Fin a → ℝ) (hu : ∀ i, project v (z i) = x i p) (j : Fin a) :
    |v j| ≤ 2*D + 1 := by
  let c := good s (fun i => normSq (z i)) D
  have hb : ∑ i ∈ cᶜ, w i ≤ 2*ε :=
    good_bad hd m.pos (fun i => normSq_nonneg _) ((trace_iso m).le.trans ha) hs
  have h : normSq v ≤ 2*D := by
    refine second_bound c hd.le he hk m.pos m.prob (m.iso v) (m.four v) hb ?_
    intro i hi
    rw [hu]
    change i ∈ good s (fun i => normSq (z i)) D at hi
    rw [hg] at hi
    exact (coord_sq (x i) p).trans (Finset.mem_filter.mp hi).2
  exact abs_le_of_sq_le_sq ((coord_sq v j).trans (by nlinarith)) (by positivity)

/-- Each chosen entry dominates the entries to its right.
Right multiplication by a bounded lower triangular matrix can only
increase it by a bounded factor. -/
lemma height_bound {r C : ℝ} {row col : Fin a → ℝ} {j : Fin a}
    (hpos : 0 < row j) (hC : 0 ≤ C) (hr : (a : ℝ) * C < r)
    (hrow : ∀ h, j ≤ h → |row h| ≤ row j) (hcol : ∀ h, h < j → col h = 0)
    (hb : ∀ h, |col h| ≤ C) :
    project row col < row j * r := by
  calc
    _ ≤ ∑ _h : Fin a, row j * C := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      rcases lt_or_ge h j with h' | h'
      · rw [hcol h h',mul_zero]
        exact mul_nonneg hpos.le hC
      · exact le_trans (le_abs_self _) (by
          rw [abs_mul]
          exact mul_le_mul (hrow h h') (hb h) (abs_nonneg _) hpos.le)
    _ = row j * ((a : ℝ)*C) := by simp; ring
    _ < _ := mul_lt_mul_of_pos_left hr hpos

end TransportAudit.Grid
