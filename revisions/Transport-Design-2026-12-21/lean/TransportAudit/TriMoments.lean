import TransportAudit.TriCubic

noncomputable section
namespace TransportAudit.Three

variable {x y z p q r v : ℝ}

structure Gaussian (x y z p q r v : ℝ) : Prop where
  mass : p+q+r = 1
  mean : p*x+q*y+r*z = 0
  sq : p*x^2+q*y^2+r*z^2 = v
  cube : p*x^3+q*y^3+r*z^3 = 0
  four : p*x^4+q*y^4+r*z^4 = 3*v^2

lemma rotate (g : Gaussian x y z p q r v) : Gaussian y z x q r p v := by
  constructor
  · linarith only [g.mass]
  · linarith only [g.mean]
  · linarith only [g.sq]
  · linarith only [g.cube]
  · linarith only [g.four]

lemma necessity (hv : 0 < v) (g : Gaussian x y z p q r v) : Nodes x y z v := by
  constructor
  · apply mul_left_cancel₀ hv.ne'
    unfold pair
    linear_combination -g.four + (x+y+z)*g.cube - (x*y+x*z+y*z)*g.sq + x*y*z*g.mean
  · linear_combination g.cube - (x+y+z)*g.sq + (x*y+x*z+y*z)*g.mean - x*y*z*g.mass

lemma sufficiency (m : Nodes x y z v)
    (h0 : p+q+r=1) (h1 : p*x+q*y+r*z=0) (h2 : p*x^2+q*y^2+r*z^2=v) :
    Gaussian x y z p q r v := by
  have hc : p*x^3+q*y^3+r*z^3=0 := by
    linear_combination (x+y+z)*h2 - (x*y+x*z+y*z)*h1 + x*y*z*h0 + m.three
  refine ⟨h0,h1,h2,hc,?_⟩
  have mp := m.two
  unfold pair at mp
  linear_combination (x+y+z)*hc - (x*y+x*z+y*z)*h2 + x*y*z*h1 - v*mp

lemma weight_identity (g : Gaussian x y z p q r v) :
    p*((x-y)*(x-z)) = v+y*z := by
  linear_combination g.sq - (y+z)*g.mean + y*z*g.mass

lemma positive (hv : 0 < v) (g : Gaussian x y z p q r v) : 0 < p := by
  have he : p*((x-y)*(x-z))^2 = 2*v^2+v*(y+z)^2+(v+y*z)^2 := by
    linear_combination g.four - 2*(y+z)*g.cube + (y^2+4*y*z+z^2)*g.sq
      - 2*y*z*(y+z)*g.mean + (y*z)^2*g.mass
  by_contra! h
  have ht := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ((x-y)*(x-z)))
  rw [he] at ht
  exact ht.not_gt (by positivity)

def weight (x y z v : ℝ) : ℝ := (v+y*z)/((x-y)*(x-z))

lemma identify (hxy : x ≠ y) (hxz : x ≠ z) (g : Gaussian x y z p q r v) :
    p = weight x y z v :=
  (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz))).mpr (weight_identity g)

set_option maxHeartbeats 600000 in
lemma rule (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (m : Nodes x y z v) :
    Gaussian x y z (weight x y z v) (weight y z x v) (weight z x y v) v := by
  have e1 := sub_ne_zero.mpr hxy
  have e2 := sub_ne_zero.mpr hxz
  have e3 := sub_ne_zero.mpr hyz
  unfold weight
  rw [show y-x= -(x-y) by ring, show z-x= -(x-z) by ring, show z-y= -(y-z) by ring]
  apply sufficiency m <;> field_simp <;> ring

end TransportAudit.Three
