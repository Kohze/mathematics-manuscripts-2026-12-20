import TransportAudit.BinaryScale

noncomputable section
namespace TransportAudit.Binary

def det (b c d x z e f g j m n h : ℝ) : ℝ :=
    let P := p b c d h
    let Q := q b c d x h
    let R := r b c x
    (P*e+Q*f+R*g) * (P*(j-h*b/2)+Q*(2*z*b-h*c)+R*(h^2+m-3*h*d/2)) -
    (Q*(j-h*b/2)+R*(2*z*b-h*c)) * (P*f+Q*g+R*(-z*h+n))

def lead (b c x z e f g : ℝ) : ℝ :=
  b^2/2 * (b*e-x*f) + x*b/2 * (-b*f+x*g-r b c x*z)

def leadZero (c x z g j : ℝ) : ℝ := -(x*g-r 0 c x*z)*(x*j-r 0 c x*c)

variable {b c d x z e f g j m n : ℝ}

set_option maxHeartbeats 1500000 in
lemma degree_three (hx : x ≠ 0) (hh : lead b c x z e f g ≠ 0) (d j m n : ℝ) :
    ∃ h, openRange b c d x h ∧ det b c d x z e f g j m n h ≠ 0 := by
  let P := fun t => (b*d-c^2)*t-b
  let Q := fun t => (b*c-x*d)*t+x
  let R := r b c x
  let k := fun t => (P t*e+Q t*f+R*g*t) *
        (P t*(j*t-b/2)+Q t*(2*z*b*t-c)+R*(1+m*t^2-3*d*t/2)) -
      (Q t*(j*t-b/2)+R*(2*z*b*t-c)*t) * (P t*f+Q t*g+R*(-z+n*t))
  refine large hx _ 3 k ?_ ?_ ?_
  · unfold k P Q
    fun_prop
  · have he : k 0 = lead b c x z e f g := by
      unfold k P Q R lead r
      ring
    rwa [he]
  · intro t ht
    unfold k P Q R det p q
    dsimp only
    field_simp
    ring

set_option maxHeartbeats 900000 in
lemma degree_two (hx : x ≠ 0) (hh : leadZero c x z g j ≠ 0) (d e m n : ℝ) :
    ∃ h, openRange 0 c d x h ∧ det 0 c d x z e 0 g j m n h ≠ 0 := by
  let Q := fun t => x-x*d*t
  let R := x*c
  let k := fun t => (-c^2*e+R*g) * (-c^2*j*t^2 - R*d*t/2+R*m*t^2) -
      (Q t*j-R*c)*(Q t*g+R*(-z+n*t))
  refine large hx _ 2 k ?_ ?_ ?_
  · unfold k Q
    fun_prop
  · have he : k 0 = leadZero c x z g j := by
      unfold k Q R leadZero r
      ring
    rwa [he]
  · intro t ht
    unfold k Q R det p q r
    dsimp only
    field_simp
    ring

end TransportAudit.Binary
