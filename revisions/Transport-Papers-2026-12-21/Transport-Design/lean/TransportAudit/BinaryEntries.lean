import TransportAudit.BinaryDegree

noncomputable section
namespace TransportAudit.Binary

def u (z : ℝ) : ℝ := 1/z-z
def x (a z : ℝ) : ℝ := a-u z
def e (a z : ℝ) : ℝ := (u z)^2-2-3*u z*a/2
def f (b z : ℝ) : ℝ := -(2*u z-z)*b/2
def g (c z : ℝ) : ℝ := z^2-1-(u z-2*z)*c/2
def j (a z : ℝ) : ℝ := z^2-1+z*a
def m (c z : ℝ) : ℝ := z^2-2+3*z*c

/-- Precisely the two open-set conditions and the projected determinant
of the manuscript, with the original tensor entries as inputs. -/
def certificate (a b c d z h : ℝ) : Prop :=
  0 < z ∧ openRange b (c+z) d (x a z) h ∧
  det b (c+z) d (x a z) z (e a z) (f b z) (g c z)
    (j a z) (m c z) (3*z*d/2) h ≠ 0

def X (a z : ℝ) : ℝ := a*z-1+z^2
def E (a z : ℝ) : ℝ := (1-z^2)^2-2*z^2-3*(1-z^2)*a*z/2
def F (b z : ℝ) : ℝ := -(2-3*z^2)*b/2
def G (c z : ℝ) : ℝ := z*(z^2-1)-(1-3*z^2)*c/2
def R (a b c z : ℝ) : ℝ := X a z*(c+z)-b^2*z

lemma Xnz {a z : ℝ} (hz : 0 < z) (hx : X a z ≠ 0) : x a z ≠ 0 := by
  have he : x a z * z = X a z := by unfold x u X; field_simp; ring
  exact left_ne_zero_of_mul (he.symm ▸ hx : x a z*z ≠ 0)

def L (a b c z : ℝ) : ℝ :=
  b^2/2*z * (b*E a z-X a z*F b z) +
    X a z*b/2*(-b*z*F b z+X a z*G c z-R a b c z*z^2)

def L0 (a b z : ℝ) : ℝ :=
  b^2/2 * (b*E a z-X a z*F b z) +
    X a z*b/2*(-b*F b z+X a z*(z^2-1)-R a b 0 z*z)

set_option maxHeartbeats 600000 in
lemma scaled (a b c z : ℝ) (hz : 0 < z) :
    L a b c z = z^3 * lead b (c+z) (x a z) z (e a z) (f b z) (g c z) := by
  unfold L E F G R X lead r x e f g u
  field_simp
  ring

lemma factored (a b z : ℝ) : L a b 0 z = z*L0 a b z := by
  unfold L L0 G
  ring

lemma start (a b c : ℝ) : L a b c 0 = -b*c/4 := by
  unfold L X G
  ring

lemma start0 (a b : ℝ) : L0 a b 0 = -b*(b^2+1)/2 := by
  unfold L0 X E F
  ring

def M (a c z : ℝ) : ℝ := -(X a z*G c z-R a 0 c z*z^2)*(X a z*j a z-R a 0 c z*(c+z))
def M0 (a z : ℝ) : ℝ := -(X a z*(z^2-1)-R a 0 0 z*z)*(X a z*j a z-R a 0 0 z*z)

lemma scaled2 (a c z : ℝ) (hz : 0 < z) :
    M a c z = z^3 * leadZero (c+z) (x a z) z (g c z) (j a z) := by
  unfold M G R X leadZero r x g u
  field_simp
  ring

lemma factored2 (a z : ℝ) : M a 0 z = z*M0 a z := by
  unfold M M0 G
  ring

lemma start2 (a c : ℝ) : M a c 0 = -c*(1+c^2)/2 := by
  unfold M R X G j
  ring

lemma start20 (a : ℝ) : M0 a 0 = -1 := by
  unfold M0 X j
  ring

end TransportAudit.Binary
