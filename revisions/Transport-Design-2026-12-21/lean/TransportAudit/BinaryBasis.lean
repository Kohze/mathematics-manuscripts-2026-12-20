import TransportAudit.BinaryRoots

noncomputable section
namespace TransportAudit.Binary

section
variable {P Q R x b c y : ℝ}

def Independent (u v w t A B C D E F G H : ℝ) : Prop :=
  ∀ i j k l : ℝ,
      i*A+j*E+k*u^3+l*w^3 = 0 →
      i*B+j*F+k*u^2*v+l*w^2*t = 0 →
      i*C+j*G+k*u*v^2+l*w*t^2 = 0 →
      i*D+j*H+k*v^3+l*t^3 = 0 →
      i=0 ∧ j=0 ∧ k=0 ∧ l=0

lemma linear_two {i j a b c d : ℝ} (hd : a*d-b*c ≠ 0)
    (h1 : a*i+b*j=0) (h2 : c*i+d*j=0) : i=0 ∧ j=0 := by
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination d*h1 - b*h2
  · apply mul_left_cancel₀ hd
    linear_combination a*h2 - c*h1

lemma basis (p : Pair P Q R x b c y) (A B C D E F G H : ℝ)
    (hd : (P*A+Q*B+R*C)*(P*F+Q*G+R*H)-(P*E+Q*F+R*G)*(P*B+Q*C+R*D) ≠ 0) :
    Independent p.u p.v p.w p.t A B C D E F G H := by
  obtain ⟨_,_,u,v,w,t,h1,h2,hs,_,_,_,_⟩ := p
  change Independent u v w t A B C D E F G H
  intro i j k l he hf hg hh
  have hb : i = 0 ∧ j = 0 := by
    refine linear_two hd ?_ ?_
    · linear_combination P*he + Q*hf + R*hg - k*u*h1 - l*w*h2
    · linear_combination P*hf + Q*hg + R*hh - k*v*h1 - l*t*h2
  obtain ⟨rfl,rfl⟩ := hb
  have h3 := pow_ne_zero 3 (sub_ne_zero.mpr hs)
  refine ⟨rfl,rfl,?_,?_⟩
  · apply mul_left_cancel₀ h3
    linear_combination t^3*he - 3*t^2*w*hf + 3*t*w^2*hg - w^3*hh
  · apply mul_left_cancel₀ h3
    linear_combination -v^3*he + 3*v^2*u*hf - 3*v*u^2*hg + u^3*hh

end

/-- Two nonzero signed cubes for the residual, completing the explicitly
given weight derivative columns to a basis. All target entries are arbitrary. -/
theorem planar (a b c d : ℝ) :
    ∃ (z h : ℝ) (s : Pair (p b (c+z) d h) (q b (c+z) d (x a z) h)
      (r b (c+z) (x a z)) (x a z) b (c+z) (d-h)),
      0 < z ∧ 0 < h ∧ s.α ≠ 0 ∧ s.β ≠ 0 ∧
      Independent s.u s.v s.w s.t
       (e a z) (f b z) (g c z) (-z*h+3*z*d/2)
       0 (j a z-h*b/2) (2*z*b-h*(c+z)) (h^2+m c z-3*h*d/2) := by
  obtain ⟨z,h,hz,⟨hh,hq,hr⟩,hd⟩ := binary a b c d
  obtain ⟨s⟩ := split_cubes (x:=x a z) (b:=b) (c:=c+z) (y:=d-h) hq hr
    (by unfold p q r; ring) (by unfold p q r; ring)
  obtain ⟨hα,hβ⟩ := s.coeffs hq
  refine ⟨z,h,s,hz,hh,hα,hβ,basis s _ _ _ _ _ _ _ _ ?_⟩
  simpa only [det,mul_zero,zero_add] using hd

end TransportAudit.Binary
