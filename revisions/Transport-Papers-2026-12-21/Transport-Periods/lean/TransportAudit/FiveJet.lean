import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.Real

noncomputable section
namespace TransportAudit.Five

/- A rational first-order enclosure with a certified error on differences. -/
abbrev I := Fin 5
abbrev Point := I → ℝ
abbrev Center := I → ℚ

structure Jet where
  value : ℚ
  grad : Center
  error : ℚ

def size (v : Center) : ℚ := |v 0| + |v 1| + |v 2| + |v 3| + |v 4|

def Jet.L (a : Jet) : ℚ := size a.grad + a.error

def Jet.add (a b : Jet) : Jet :=
  ⟨a.value + b.value, fun i => a.grad i + b.grad i, a.error + b.error⟩

def Jet.neg (a : Jet) : Jet :=
  ⟨-a.value, fun i => -a.grad i, a.error⟩

def Jet.mul (d : ℚ) (a b : Jet) : Jet :=
  ⟨a.value * b.value, fun i => a.value * b.grad i + b.value * a.grad i,
   |a.value| * b.error + |b.value| * a.error + 2 * d * a.L * b.L⟩

inductive Form
| scalar (q : ℚ)
| coord (i : I)
| add (a b : Form)
| neg (a : Form)
| mul (a b : Form)

instance : Add Form := ⟨Form.add⟩
instance : Neg Form := ⟨Form.neg⟩
instance : Sub Form := ⟨fun a b => Form.add a (Form.neg b)⟩
instance : Mul Form := ⟨Form.mul⟩

def Form.eval (x : Point) : Form → ℝ
| .scalar q => q
| .coord i => x i
| .add a b => a.eval x + b.eval x
| .neg a => -a.eval x
| .mul a b => a.eval x * b.eval x

@[simp] lemma eval_add (x : Point) (a b : Form) :
    (a + b).eval x = a.eval x + b.eval x := rfl
@[simp] lemma eval_neg (x : Point) (a : Form) : (-a).eval x = -a.eval x := rfl
@[simp] lemma eval_sub (x : Point) (a b : Form) :
    (a - b).eval x = a.eval x - b.eval x := (sub_eq_add_neg _ _).symm
@[simp] lemma eval_mul (x : Point) (a b : Form) :
    (a * b).eval x = a.eval x * b.eval x := rfl
@[simp] lemma eval_coord (x : Point) (i : I) : (Form.coord i).eval x = x i := rfl
@[simp] lemma eval_scalar (x : Point) (q : ℚ) : (Form.scalar q).eval x = (q : ℝ) := rfl

def Form.jet (c : Center) (d : ℚ) : Form → Jet
| .scalar q => ⟨q, fun _ => 0, 0⟩
| .coord i => ⟨c i, fun j => if i = j then 1 else 0, 0⟩
| .add a b => (a.jet c d).add (b.jet c d)
| .neg a => (a.jet c d).neg
| .mul a b => Jet.mul d (a.jet c d) (b.jet c d)

def asReal (c : Center) : Point := fun i => c i
def cube (c : Center) (d : ℚ) := Metric.closedBall (asReal c) (d : ℝ)
def lin (v : Center) (h : Point) : ℝ := ∑ i, (v i : ℝ) * h i

structure Valid (c : Center) (d : ℚ) (f : Point → ℝ) (j : Jet) : Prop where
  atCenter : f (asReal c) = (j.value : ℝ)
  nonneg : 0 ≤ j.error
  diff : ∀ x ∈ cube c d, ∀ y ∈ cube c d,
    |f x - f y - lin j.grad (x-y)| ≤ (j.error : ℝ) * ‖x-y‖

end TransportAudit.Five
