import TransportAudit.Planar
import Mathlib.Tactic.FieldSimp

/-! Relate the change of time to a change of lattice. -/
noncomputable section
namespace TransportAudit.Spectrum

def zoom (r : ℝ) (v : Plane) : Plane := (v.1 / r, r * v.2)
def back (r : ℝ) (v : Plane) : Plane := (r * v.1, v.2 / r)

def flow (L : AddSubgroup Plane) (r : ℝ) : AddSubgroup Plane where
  carrier := {v | back r v ∈ L}
  add_mem' := by
    intro v w hv hw
    show back r (v+w) ∈ L
    rw [show back r (v+w) = back r v + back r w by simp [back,mul_add,add_div]]
    exact L.add_mem hv hw
  zero_mem' := by
    show back r 0 ∈ L
    rw [show back r 0 = 0 by ext <;> simp [back]]
    exact L.zero_mem
  neg_mem' := by
    intro v hv
    show back r (-v) ∈ L
    rw [show back r (-v) = -back r v by simp [back,neg_div]]
    exact L.neg_mem hv

variable {L : AddSubgroup Plane} {r : ℝ}

lemma revertZoom (hr : 0 < r) (v : Plane) : back r (zoom r v) = v := by
  ext <;> simp [back,zoom,hr.ne',mul_div_cancel₀]

lemma zoomBack (hr : 0 < r) (v : Plane) : zoom r (back r v) = v := by
  ext <;> simp [back,zoom,hr.ne',mul_div_cancel₀]

lemma zoom_mem (hr : 0 < r) {v : Plane} (hv : v ∈ L) : zoom r v ∈ flow L r := by
  show back r (zoom r v) ∈ L
  rwa [revertZoom hr]

def transport (L : AddSubgroup Plane) (hr : 0 < r) : Upper L ≃ Upper (flow L r) where
  toFun v := ⟨zoom r v.val, zoom_mem hr v.property.1, mul_pos hr v.property.2⟩
  invFun v := ⟨back r v.val, v.property.1, div_pos v.property.2 hr⟩
  left_inv v := Subtype.ext (revertZoom hr v.val)
  right_inv v := Subtype.ext (zoomBack hr v.val)

theorem flow_regular (hL : Regular L) (hr : 1 ≤ r) : Regular (flow L r) := by
  have hp : 0 < r := by linarith
  constructor
  · intro v hv e
    have z := hL.vertical (back r v) hv (by simp [back,e])
    rw [← zoomBack hp v,z]
    simp [zoom]
  · intro v hv e
    have z := hL.horizontal (back r v) hv (by simp [back,e])
    rw [← zoomBack hp v,z]
    simp [zoom]
  · rw [← (transport L hp).summable_iff]
    apply (hL.total.mul_left (r^2)).of_norm_bounded
    intro v
    change ‖mass (zoom r v.val)‖ ≤ r^2 * mass v.val
    unfold mass zoom atom
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, div_div_eq_mul_div,
      mul_div_assoc', mul_comm (r^2)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ r^2 by nlinarith) (sq_nonneg v.val.2)]

theorem flow_profile (L : AddSubgroup Plane) (hr : 0 < r) (u : ℝ) :
    profile (flow L r) u = profile L (r^2*u) := by
  unfold profile
  rw [← (transport L hr).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro v
  change 2*u*(Real.exp (-u*(r*v.val.2)^2)/(v.val.1/r)^2) = _
  rw [show -u*(r*v.val.2)^2 = -(r^2*u)*v.val.2^2 by ring, div_pow, div_div_eq_mul_div]
  ring

theorem symmetry (hL : Regular L) (hr : 1 ≤ r)
    (period : ∀ u : ℝ, 0 < u → profile L (r^2*u) = profile L u) :
    flow L r = L ∨ (∀ v, v ∈ flow L r ↔ flip v ∈ L) := by
  apply rigidity (flow_regular hL hr) hL
  intro n
  rw [flow_profile L (by linarith : 0 < r), period _ (by positivity)]

end TransportAudit.Spectrum
