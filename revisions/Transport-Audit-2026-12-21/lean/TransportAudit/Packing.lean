import TransportAudit.Flow
import Mathlib.Analysis.PSeries

/-! A direct summability check for lattices with |x y| ≥ 1/4 at all nonzero points. -/
noncomputable section
namespace TransportAudit.Spectrum

def Strong (L : AddSubgroup Plane) := ∀ v ∈ L, v ≠ 0 → 1 ≤ 16 * v.1^2 * v.2^2

def box (v : Plane) : ℤ × ℤ := (⌊2*v.1⌋,⌊2*v.2⌋)
def decay (i : ℤ) := 1 / (1 + (i:ℝ)^2)

lemma decay_sum : Summable decay := by
  have hs := Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)
  have ht : Summable (fun i : ℤ => if i = 0 then (1:ℝ) else 0) := (hasSum_ite_eq _ _).summable
  apply (hs.add ht).of_nonneg_of_le
  · intro i
    unfold decay
    positivity
  intro i
  simp only [decay]
  by_cases h : i = 0
  · norm_num [h]
  rw [ite_eq_right h, add_zero]
  have hi : (i:ℝ) ≠ 0 := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma floor_close {x y : ℝ} (h : ⌊2*x⌋ = ⌊2*y⌋) : (x-y)^2 < 1/4 := by
  have a := Int.floor_le (2*x)
  have b := Int.lt_floor_add_one (2*x)
  rw [h] at a b
  have lo : 0 < 1/2+(x-y) := by linarith [Int.lt_floor_add_one (2*y)]
  have hi : 0 < 1/2-(x-y) := by linarith [Int.floor_le (2*y)]
  nlinarith [mul_pos lo hi]

lemma floor_bound (x : ℝ) : 1 + (⌊2*x⌋:ℝ)^2 ≤ 8*(1+x^2) := by
  have a := Int.floor_le (2*x)
  have b := Int.lt_floor_add_one (2*x)
  have h : (2*x-(⌊2*x⌋:ℝ))^2 ≤ 1 := by
    exact pow_le_one₀ (by linarith) (by linarith)
  nlinarith [sq_nonneg (2*x + (2*x-(⌊2*x⌋:ℝ)))]

lemma gaussian_bound (y : ℝ) : (1+16*y^2)*(1+y^2) ≤ 50 * Real.exp (y^2) := by
  have a := Real.pow_div_factorial_le_exp (y^2) (sq_nonneg y) 2
  norm_num [Nat.factorial] at a
  nlinarith [Real.add_one_le_exp (y^2), sq_nonneg y]

lemma majorant (v : Plane) (h : 1 ≤ 16 * v.1^2 * v.2^2) :
    ‖mass v‖ ≤ 3200 * (decay (box v).1 * decay (box v).2) := by
  have hx : v.1 ≠ 0 := by intro e; norm_num [e] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold mass atom; positivity)]
  simp only [mass,atom,box,decay, Real.exp_neg]
  field_simp
  rw [mul_comm v.1 (2:ℝ), mul_comm v.2 (2:ℝ)]
  have h₁ : 1+v.1^2 ≤ v.1^2*(1+16*v.2^2) := by linarith
  have h₂ := mul_le_mul (floor_bound v.1) (floor_bound v.2) (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+v.2^2)
  have h₄ := mul_le_mul_of_nonneg_left (gaussian_bound v.2) (sq_nonneg v.1)
  apply (div_le_iff₀ (sq_pos_of_ne_zero hx)).mpr
  linarith only [h₂,h₃,h₄]

variable {L : AddSubgroup Plane}

lemma box_inj (h : Strong L) : Function.Injective (fun i : Upper L => box i.val) := by
  intro v w e
  apply Subtype.ext
  by_contra hv
  have d := h _ (L.sub_mem v.property.1 w.property.1) (sub_ne_zero.mpr hv)
  have a := floor_close (show ⌊2*v.val.1⌋ = ⌊2*w.val.1⌋ from congrArg Prod.fst e)
  have b := floor_close (show ⌊2*v.val.2⌋ = ⌊2*w.val.2⌋ from congrArg Prod.snd e)
  simp only [Prod.fst_sub,Prod.snd_sub] at d
  nlinarith [mul_le_mul_of_nonneg_right a.le (sq_nonneg (v.val.2-w.val.2))]

theorem regular (h : Strong L) : Regular L := by
  constructor
  · intro v hv e
    by_contra ne
    have H := h _ hv ne
    norm_num [e] at H
  · intro v hv e
    by_contra ne
    have H := h _ hv ne
    norm_num [e] at H
  · have hn (i : ℤ) : 0 ≤ decay i := by unfold decay; positivity
    have s := decay_sum.mul_of_nonneg decay_sum hn hn
    apply ((s.comp_injective (box_inj h)).mul_left 3200).of_norm_bounded
    intro v
    exact majorant v.val (h _ v.property.1 (fun e => v.property.2.ne'
      (congrArg Prod.snd e)))

end TransportAudit.Spectrum
