import TransportAudit.Atoms

/-! The inverse problem for a planar lattice without axis vectors.
    Use positive heights only, since the negative points give the same contribution.
    Evaluating the quadratic energy divided by 2u at u = n + 1 gives the moments below. -/
noncomputable section
namespace TransportAudit.Spectrum

abbrev Plane := ℝ × ℝ
abbrev Upper (L : AddSubgroup Plane) := {v : Plane // v ∈ L ∧ 0 < v.2}
def atom (v : Plane) := Real.exp (-v.2^2)
def mass (v : Plane) := atom v / v.1^2
def flip (v : Plane) : Plane := (-v.1,v.2)

@[simp] lemma flip_flip (v : Plane) : flip (flip v) = v := by simp [flip]
@[simp] lemma flip_neg (v : Plane) : flip (-v) = -flip v := by simp [flip]
lemma flip_add (v w : Plane) : flip (v+w) = flip v + flip w := by simp [flip,add_comm]

structure Regular (L : AddSubgroup Plane) : Prop where
  vertical : ∀ v ∈ L, v.1 = 0 → v = 0
  horizontal : ∀ v ∈ L, v.2 = 0 → v = 0
  total : Summable (fun i : Upper L => mass i.val)

variable {L M : AddSubgroup Plane}

lemma sameHeight (hL : Regular L) {v w : Plane} (hv : v ∈ L) (hw : w ∈ L)
    (e : v.2 = w.2) : v = w := by
  apply sub_eq_zero.mp
  exact hL.horizontal _ (L.sub_mem hv hw) (sub_eq_zero.mpr e)

lemma nonzeroX (hL : Regular L) (v : Upper L) : v.val.1 ≠ 0 := by
  intro e
  have E := hL.vertical _ v.property.1 e
  exact (ne_of_gt v.property.2) (congrArg Prod.snd E)

lemma height_of_atom {v w : Plane} (hv : 0 < v.2) (hw : 0 < w.2)
    (e : atom v = atom w) : v.2 = w.2 := by
  have hs := Real.exp_injective e
  nlinarith [show -v.2^2 = -w.2^2 from hs]

def data (hL : Regular L) : Data (Upper L) where
  z v := atom v.val
  w v := mass v.val
  pos v := div_pos (Real.exp_pos _) (sq_pos_of_ne_zero (nonzeroX hL v))
  interval v := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  total := hL.total
  inj := by
    intro v w h
    exact Subtype.ext (sameHeight hL v.property.1 w.property.1
      (height_of_atom v.property.2 w.property.2 h))

def profile (L : AddSubgroup Plane) (u : ℝ) :=
  2*u * (∑' v : Upper L, Real.exp (-u*v.val.2^2) / v.val.1^2)

theorem sample (hL : Regular L) (n : ℕ) :
    profile L (n+1) = 2*(n+1:ℝ)*(data hL).moment n := by
  unfold profile Data.moment data
  congr 1
  apply tsum_congr
  intro v
  change _ = mass v.val * atom v.val ^ n
  unfold mass atom
  rw [← Real.exp_nat_mul, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2
  ring

lemma positiveMatch (hL : Regular L) (hM : Regular M)
    (eq : ∀ n : ℕ, profile L (n+1) = profile M (n+1)) (v : Upper L) :
    v.val ∈ M ∨ flip v.val ∈ M := by
  have moments (k : ℕ) : (data hL).moment k = (data hM).moment k := by
    have H := eq k
    rw [sample hL, sample hM] at H
    exact mul_left_cancel₀ (by positivity) H
  obtain ⟨w,hat,hw⟩ := identify (data hL) (data hM) moments v
  change atom w.val = atom v.val at hat
  change atom w.val / w.val.1^2 = atom v.val / v.val.1^2 at hw
  have hy := height_of_atom w.property.2 v.property.2 hat
  rw [hat, div_eq_div_iff (pow_ne_zero _ (nonzeroX hM w)) (pow_ne_zero _ (nonzeroX hL v))] at hw
  have hx := mul_left_cancel₀ (ne_of_gt (show 0 < atom v.val from Real.exp_pos _)) hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with a|a
  · left
    rw [show v.val = w.val from Prod.ext a hy.symm]
    exact w.property.1
  · right
    rw [show flip v.val = w.val from Prod.ext (by simp [flip,a]) hy.symm]
    exact w.property.1

theorem cover (hL : Regular L) (hM : Regular M)
    (eq : ∀ n : ℕ, profile L (n+1) = profile M (n+1)) (v : Plane) (hv : v ∈ L) :
    v ∈ M ∨ flip v ∈ M := by
  rcases lt_trichotomy 0 v.2 with h|h|h
  · exact positiveMatch hL hM eq ⟨v,hv,h⟩
  · left
    rw [hL.horizontal _ hv h.symm]
    exact M.zero_mem
  · have hm := positiveMatch hL hM eq ⟨-v,L.neg_mem hv,neg_pos.mpr h⟩
    simpa using hm

lemma uniformSigns (c : ∀ v ∈ L, v ∈ M ∨ flip v ∈ M) :
    (∀ v ∈ L, v ∈ M) ∨ ∀ v ∈ L, flip v ∈ M := by
  by_cases a : ∀ v ∈ L, v ∈ M
  · exact Or.inl a
  right
  obtain ⟨v,hv,nv⟩ : ∃ v ∈ L, v ∉ M := by
    by_contra! h
    exact a h
  have fv := (c v hv).resolve_left nv
  intro w hw
  by_contra nw
  have mw := (c w hw).resolve_right nw
  rcases c _ (L.add_mem hv hw) with h|h
  · exact nv (by simpa using M.sub_mem h mw)
  · rw [flip_add] at h
    exact nw (by simpa using M.sub_mem h fv)

/-- The samples at positive integer values of the Laplace parameter already
    determine the entire planar subgroup, up to reflection of the physical axis. -/
theorem rigidity (hL : Regular L) (hM : Regular M)
    (eq : ∀ n : ℕ, profile L (n+1) = profile M (n+1)) :
    L = M ∨ (∀ v, v ∈ L ↔ flip v ∈ M) := by
  have rev := cover hM hL (fun n => (eq n).symm)
  rcases uniformSigns (cover hL hM eq) with incl|incl
  · left
    apply le_antisymm (fun v hv => incl v hv)
    intro w hw
    rcases rev w hw with h | h
    · exact h
    · rwa [sameHeight hM hw (incl _ h) rfl]
  · right
    intro w
    refine ⟨incl w, fun h => ?_⟩
    rcases rev _ h with e | e
    · have he : w = flip w := by simpa only [flip_flip] using sameHeight hM (incl _ e) h rfl
      exact he.symm ▸ e
    · simpa using e

end TransportAudit.Spectrum
