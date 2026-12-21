import TransportAudit.FiveJet

noncomputable section
namespace TransportAudit.Five

/- The moment and adjugate equations, polymorphic so the formulas checked
   on expressions and on real numbers are exactly the same. -/
variable {A : Type} [Add A] [Sub A] [Neg A] [Mul A]

def pZero (one : A) (p : I → A) := one - p 0 - p 1 - p 2 - p 3

def central (one : A) (p : I → A) (h : A → A) : A :=
  let r := p 4
  let g := r*r - one
  let μ := p 0 * (r*r) + p 1 * r + p 2 * g + p 3 * (-(r*r))
  pZero one p * h (-μ) + p 0 * h (r*r - μ) + p 1 * h (r - μ) +
    p 2 * h (g - μ) + p 3 * h (-(r*r) - μ)

def adjForm (p : I → A) (a b c u v w : A) : A :=
  let y := p 1
  let h := p 2
  let t := p 0 - p 3
  let q11 := (p 0 + p 3) - t*t
  let q12 := -(t*y)
  let q13 := -(t*h)
  let q22 := y-y*y
  let q23 := -(y*h)
  let q33 := h-h*h
  let a11 := q22*q33 - q23*q23
  let a12 := q13*q23 - q12*q33
  let a13 := q12*q23 - q13*q22
  let a22 := q11*q33 - q13*q13
  let a23 := q12*q13 - q11*q23
  let a33 := q11*q22 - q12*q12
  a * (a11*u + a12*v + a13*w) + b * (a12*u + a22*v + a23*w) +
    c * (a13*u + a23*v + a33*w)

def equations (n : ℚ → A) (p : I → A) (i : I) : A :=
  let r := p 4
  let g := r*r - n 1
  let m₂ := central (n 1) p (fun t => t*t)
  let m₃ := central (n 1) p (fun t => t*t*t)
  let m₄ := central (n 1) p (fun t => t*t*(t*t))
  let uu := adjForm p (-g) (n 0) (n 1+g) (-g) (n 0) (n 1+g)
  let uv := adjForm p (-g) (n 0) (n 1+g) (-r) (n 1) r
  let vv := adjForm p (-r) (n 1) r (-r) (n 1) r
  if i = 0 then m₃
  else if i = 1 then m₄ - n 3 * (m₂*m₂)
  else if i = 2 then uu - g*vv
  else if i = 3 then n 2 * uv - r*vv
  else r*r*r - r - n 1

def eqExpr : I → Form := equations Form.scalar Form.coord
def system (x : Point) : Point := equations (fun q => (q : ℝ)) x

def center : Center := ![202181881531413958 / 10^18, 80522624771727072 / 10^18,
    140173865576596807 / 10^18, 30648228542184191 / 10^18, 1324717957244746026 / 10^18]
def radius : ℚ := 1 / 10^15

def precond : I → Center :=
  ![![-168085, -196572, 10187435, -7398215, 225275],
    ![-37757, -52486, -11791565, 9093250, -293055],
    ![-81509, -100379, -19994191, 10488348, -421687],
    ![-70019, 67534, 4503381, -2708183, 92821],
    ![0, 0, 0, 0, 234487]]

def iteration (i : I) : Form :=
  let e (k : I) := Form.scalar (precond i k) * eqExpr k
  Form.coord i - Form.scalar (1 / 1000000) * (e 0 + e 1 + e 2 + e 3 + e 4)

def Certified (i : I) : Prop :=
  let j := (iteration i).jet center radius
  |j.value - center i| ≤ radius / 2 ∧ j.L ≤ 1 / 2

instance (i : I) : Decidable (Certified i) := by unfold Certified; infer_instance

set_option maxHeartbeats 800000 in
lemma eval_eq (x : Point) (i : I) : (eqExpr i).eval x = system x i := by
  unfold eqExpr system equations
  split_ifs <;> simp only [central, pZero, adjForm, eval_mul, eval_add, eval_neg, eval_sub,
    eval_coord, eval_scalar]

end TransportAudit.Five
