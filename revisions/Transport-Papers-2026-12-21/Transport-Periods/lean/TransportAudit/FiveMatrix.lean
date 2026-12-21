import TransportAudit.FiveSystem

noncomputable section
namespace TransportAudit.Five

def step (x : Point) : Point := fun i => (iteration i).eval x

def row (v : Center) (z : Point) : ℝ :=
  (v 0 : ℝ) * z 0 + (v 1 : ℝ) * z 1 + (v 2 : ℝ) * z 2 +
  (v 3 : ℝ) * z 3 + (v 4 : ℝ) * z 4

set_option maxHeartbeats 800000 in
lemma nonsingular (z : Point) (h : ∀ i, row (precond i) z = 0) : z = 0 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  change ((-168085 : ℚ) : ℝ) * z 0 +
    ((-196572 : ℚ) : ℝ) * z 1 +
    ((10187435 : ℚ) : ℝ) * z 2 +
    ((-7398215 : ℚ) : ℝ) * z 3 +
    ((225275 : ℚ) : ℝ) * z 4 = 0 at a
  change ((-37757 : ℚ) : ℝ) * z 0 +
    ((-52486 : ℚ) : ℝ) * z 1 +
    ((-11791565 : ℚ) : ℝ) * z 2 +
    ((9093250 : ℚ) : ℝ) * z 3 +
    ((-293055 : ℚ) : ℝ) * z 4 = 0 at b
  change ((-81509 : ℚ) : ℝ) * z 0 +
    ((-100379 : ℚ) : ℝ) * z 1 +
    ((-19994191 : ℚ) : ℝ) * z 2 +
    ((10488348 : ℚ) : ℝ) * z 3 +
    ((-421687 : ℚ) : ℝ) * z 4 = 0 at c
  change ((-70019 : ℚ) : ℝ) * z 0 +
    ((67534 : ℚ) : ℝ) * z 1 +
    ((4503381 : ℚ) : ℝ) * z 2 +
    ((-2708183 : ℚ) : ℝ) * z 3 +
    ((92821 : ℚ) : ℝ) * z 4 = 0 at d
  change ((0 : ℚ) : ℝ) * z 0 +
    ((0 : ℚ) : ℝ) * z 1 +
    ((0 : ℚ) : ℝ) * z 2 +
    ((0 : ℚ) : ℝ) * z 3 +
    ((234487 : ℚ) : ℝ) * z 4 = 0 at e
  norm_num at a b c d e
  funext i
  fin_cases i
  · change z 0 = 0
    linarith only [a,b,c,d,e]
  · change z 1 = 0
    linarith only [a,b,c,d,e]
  · change z 2 = 0
    linarith only [a,b,c,d,e]
  · change z 3 = 0
    linarith only [a,b,c,d,e]
  · change z 4 = 0
    linarith only [a,b,c,d,e]

lemma eval_step (x : Point) (i : I) :
    step x i = x i - (1 / 1000000 : ℝ) * row (precond i) (system x) := by
  simp only [step, iteration, eval_sub, eval_coord, eval_mul, eval_add, eval_eq, eval_scalar,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, row]

lemma step_iff (x : Point) : step x = x ↔ system x = 0 := by
  constructor
  · intro h
    apply nonsingular
    intro i
    have e := congrFun h i
    rw [eval_step] at e
    linarith only [e]
  · intro h
    funext i
    rw [eval_step, h]
    simp [row]

end TransportAudit.Five
