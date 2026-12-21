import TransportAudit.GridRow
import TransportAudit.GridMarks

noncomputable section
namespace TransportAudit.Grid

variable {ι : Type} [DecidableEq ι] [Fintype ι] {a b d : ℕ}

abbrev Rows (a : ℕ) := Fin a → Fin a → ℝ
abbrev Box (d : ℕ) := Space (Fin d)

/-- Moving homogeneous coordinates. For the relative lower triangular
matrix H from y to x we require G_y = G_x H and Z_x = H Z_y. -/
def Related (g : Box d → Rows a) (z : Box d → ι → Fin a → ℝ) : Prop :=
  ∀ x ∈ unit (Fin d), ∀ y ∈ unit (Fin d), ∃ H : Rows a,
    (∀ i j, i < j → H i j = 0) ∧
    (∀ i j, g y i j = project (g x i) (fun h => H h j)) ∧
    (∀ i l, project (H l) (z y i) = z x i l)

/-- Scale separation for one entry assigned to each parameter. -/
def Separated (g : Box d → Rows a) (r : ℝ) (N : ℕ) : Prop :=
  ∀ l : Fin d, ∃ p j : Fin a,
    ContinuousOn (fun x => g x p j) (unit (Fin d)) ∧
    (∀ x ∈ unit (Fin d), 0 < g x p j ∧ ∀ h, j ≤ h → |g x p h| ≤ g x p j) ∧
    (∀ x ∈ unit (Fin d), ∀ y ∈ unit (Fin d), x l = 0 → y l = 1 →
      g y p j = g x p j * r ^ N)

/-- On a scale-separated parameter cube the moment conditions alone
force the saving of one active weight per parameter. -/
theorem cubature (w : Weights ι d) (hw : ∀ i, Continuous (w i))
    (bound : ∀ x ∈ unit (Fin d), (active w x).card ≤ b+d)
    {g : Box d → Rows a} {z : Box d → ι → Fin a → ℝ}
    {M D ε r : ℝ} (hd : 0 < D) (he : 0 < ε) (hk : 8*M*ε ≤ 1) (ha : (a : ℝ) ≤ ε * D)
    (hr : 1 ≤ r) (hr' : (a : ℝ) * (2*D+1) < r)
    (hm : ∀ x ∈ unit (Fin d), Moments (fun i => w i x) (z x) M)
    (rel : Related g z) (box : Separated g r (2^(b+d))) :
    ∃ x ∈ unit (Fin d), (active w x).card ≤ b := by
  refine support_reduction w hw (fun x hx => (hm x hx).pos) bound he ?_
  intro s _ hs T hT hU hO l x hx y hy hx0 hy1
  obtain ⟨p,j,hc,hp,hend⟩ := box l
  let mask : Box d → Finset ι := fun u => good s (fun i => normSq (z u i)) D
  have hn : s.powerset.card ≤ 2^(b+d) := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) hs
  have hg (u : Box d) (_ : u ∈ T) : mask u ∈ s.powerset :=
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine geom_marks hT hx hy (hc.mono hU) (hp x (hU hx)).1 hr
    (hend x (hU hx) y (hU hy) hx0 hy1) hn mask hg ?_
  intro u hu v hv heq
  obtain ⟨H,ht,hmul,hz⟩ := rel u (hU hu) v (hU hv)
  rw [hmul p j]
  refine height_bound (hp u (hU hu)).1 (by positivity) hr' (hp u (hU hu)).2
    (fun h h' => ht h j h') ?_
  intro h
  exact row_bound (hm v (hU hv)) hd he.le hk ha (hO hv).2.le
    (x:=z u) (s:=s) heq.symm h (H h) (fun i => hz i h) j

end TransportAudit.Grid
