import TransportAudit.TriMoments

noncomputable section
namespace TransportAudit.Three

variable {x y z p q r v : ℝ}

lemma product (hv : 0 < v) (g : Gaussian x y z p q r v) :
    p*q*r*disc x y z = 2*v^3 := by
  have n := necessity hv g
  have e : (v+y*z)*(v+z*x)*(v+x*y) =
      v^3+v^2*pair x y z+v*(x*y*z)*(x+y+z)+(x*y*z)^2 := by
    unfold pair
    ring
  rw [n.two,n.three] at e
  calc
    _ = -(p*((x-y)*(x-z)) * (q*((y-z)*(y-x))) * (r*((z-x)*(z-y)))) := by
      unfold disc
      ring
    _ = 2*v^3 := by
      rw [weight_identity g,weight_identity (rotate g),weight_identity (rotate (rotate g)),e]
      ring

lemma exact_disc (n : Nodes x y z v) :
    disc x y z = 4*(x+y+z)^4*v + 36*(x+y+z)^2*v^2 + 108*v^3 := by
  rw [discriminant,n.two,n.three]
  ring

lemma maximum (hv : 0 < v) (g : Gaussian x y z p q r v) : p*q*r ≤ 1/54 := by
  have hd := exact_disc (necessity hv g)
  have he := product hv g
  rw [hd] at he
  have hh : 108*v^3 ≤ 4*(x+y+z)^4*v + 36*(x+y+z)^2*v^2 + 108*v^3 :=
    le_add_of_nonneg_left (by positivity)
  have hp := positive hv g
  have hq := positive hv (rotate g)
  have hr := positive hv (rotate (rotate g))
  apply le_of_mul_le_mul_right _ (show 0 < v^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ p*q*r by positivity),he]

lemma equality (hv : 0 < v) (g : Gaussian x y z p q r v) :
    p*q*r = 1/54 ↔ x+y+z = 0 := by
  have he := product hv g
  rw [exact_disc (necessity hv g)] at he
  constructor
  · intro h
    rw [h] at he
    by_contra hn
    have h1 : 0 < 4*(x+y+z)^4*v + 36*(x+y+z)^2*v^2 := by positivity
    linarith only [he,h1]
  · intro hs
    rw [hs] at he
    apply mul_right_cancel₀ (show v^3 ≠ 0 by positivity)
    linarith only [he]

lemma progression (hv : 0 < v) (g : Gaussian x y z p q r v)
    (hxy : x < y) (hyz : y < z) :
    p*q*r = 1/54 ↔ x+z=2*y := by
  rw [equality hv g]
  have h := (necessity hv g).three
  constructor
  · intro hs
    rw [hs,mul_zero] at h
    have hx : x < 0 := by linarith
    have hz : 0 < z := by linarith
    have hy : y = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz.ne')).resolve_left hx.ne
    linarith
  · intro he
    have h2 := (necessity hv g).two
    unfold pair at h2
    have hy : y*(x*z + 3*v) = 0 := by linear_combination h - v*he
    have h3 : x*z + 3*v = -(2*y^2) := by linear_combination h2 - y*he
    rw [h3] at hy
    have ht : y^3 = 0 := by linarith
    have hz : y = 0 := one_root (t:=0) (by rw [ht]; norm_num)
    linarith

end TransportAudit.Three
