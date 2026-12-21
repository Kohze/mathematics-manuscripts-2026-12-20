import TransportAudit.GridMass
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace TransportAudit.Three

variable {x y z a b c v μ : ℝ}

def pair (x y z : ℝ) : ℝ := x*y + x*z + y*z

def disc (x y z : ℝ) : ℝ := ((x-y)*(x-z)*(y-z))^2

def variance (a b c μ : ℝ) : ℝ := - pair a b c / 3 - μ^2

structure Nodes (x y z v : ℝ) : Prop where
  two : pair x y z = -3*v
  three : x*y*z = -v*(x+y+z)

lemma disc_pos (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : 0 < disc x y z :=
  sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
    (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz))

lemma discriminant (x y z : ℝ) :
    disc x y z = (x+y+z)^2 * (pair x y z)^2 - 4 * (pair x y z)^3 -
      4 * (x+y+z)^3 * (x*y*z) - 27*(x*y*z)^2 + 18*(x+y+z)*pair x y z*(x*y*z) := by
  unfold disc pair
  ring

lemma odd_root (r : ℝ) : ∃ t : ℝ, t^3 = r := by
  let b := |r|+1
  have hb : 1 ≤ b := by unfold b; linarith [abs_nonneg r]
  have h : b ≤ b^3 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ 3 by decide)
  have he : |r| ≤ b := by unfold b; linarith
  have hp := intermediate_value_Icc (f:=fun t : ℝ => t^3) (a:=-b) (b:=b)
    (by linarith) (continuous_id.pow 3).continuousOn
  obtain ⟨t,_,ht⟩ := hp (show r ∈ Set.Icc ((-b)^3) (b^3) from
    ⟨by linarith [neg_abs_le r],by linarith [le_abs_self r]⟩)
  exact ⟨t,ht⟩

lemma one_root {u t : ℝ} (h : u^3 = t^3) : u = t := by
  by_contra hn
  have h0 : (u-t)*(u^2+u*t+t^2) = 0 := by linear_combination h
  have hx := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hn)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (u+t)]

lemma variance_pos (hc : a+b+c = 0) (hm : 2*μ^3 = -(a*b*c))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 0 < variance a b c μ := by
  have h := disc_pos hab hac hbc
  rw [discriminant,hc,show a*b*c = -2*μ^3 by linarith] at h
  have hs : (3*μ^2)^3 < (-pair a b c)^3 := by linarith
  have ht : 3*μ^2 < -pair a b c := by
    by_contra! h'
    have hq : 0 ≤ -pair a b c := by
      unfold pair
      nlinarith [show (a+b+c)^2 = 0 by rw [hc]; norm_num,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    exact hs.not_ge (pow_le_pow_left₀ hq h' 3)
  unfold variance
  linarith

lemma shift_nodes (hc : a+b+c = 0) (hm : 2*μ^3 = -(a*b*c)) :
    Nodes (a-μ) (b-μ) (c-μ) (variance a b c μ) := by
  constructor
  · unfold pair variance
    unfold pair
    linear_combination -2 * μ * hc
  · unfold variance pair
    linear_combination (-(a*b+a*c+b*c)/3) * hc + hm

end TransportAudit.Three
