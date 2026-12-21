import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic

noncomputable section
namespace TransportAudit.Grid

/- Cubical difference operators with integer coefficients.
   A list gives the order of the axes. Cells start at a nonnegative lattice point. -/

abbrev Node (I : Type) := I → ℕ
abbrev Form (I : Type) := List I → Node I → ℤ

variable {I : Type} [DecidableEq I]

def step (x : Node I) (i : I) (n : ℕ) : Node I :=
  fun j => if j = i then x j + n else x j

@[simp] lemma step_zero (x : Node I) (i : I) : step x i 0 = x := by
  funext j
  simp [step]

lemma step_same (x : Node I) (i : I) (n m : ℕ) :
    step (step x i n) i m = step x i (n+m) := by
  funext j
  by_cases e : j = i <;> simp [step, e, Nat.add_assoc]

lemma step_comm (x : Node I) (i j : I) (n m : ℕ) :
    step (step x i n) j m = step (step x j m) i n := by
  funext k
  unfold step
  split_ifs <;> omega

def face (c : Form I) (i : I) : Form I := fun L => c (i::L)

def delta (n : ℕ) (c : Form I) : Form I
| [], _ => 0
| i :: L, x => c L (step x i n) - c L x - delta n (face c i) L x

def liftNode (c : Form I) (i : I) (m : ℕ) : Form I :=
  fun L x => c L (step x i m)

lemma delta_lin (n : ℕ) (c b : Form I) (u v : ℤ) (L : List I) (x : Node I) :
    delta n (fun M y => u * c M y + v * b M y) L x =
    u * delta n c L x + v * delta n b L x := by
  induction L generalizing c b with
  | nil => simp [delta]
  | cons i L ih =>
    rw [delta,delta,delta]
    change _ - delta n (fun M y => u * face c i M y + v * face b i M y) L x = _
    rw [ih]
    ring

lemma delta_shift (n : ℕ) (c : Form I) (i : I) (m : ℕ) (L : List I) (x : Node I) :
    delta n (liftNode c i m) L x = delta n c L (step x i m) := by
  induction L generalizing c with
  | nil => simp [delta]
  | cons j L ih =>
    rw [delta,delta]
    change c L (step (step x j n) i m) - c L (step x i m) -
      delta n (liftNode (face c j) i m) L x = _
    rw [step_comm, ih]

lemma delta_diff (n : ℕ) (c b a : Form I) (L : List I) (x : Node I) :
    delta n (fun M y => c M y - b M y - a M y) L x =
      delta n c L x - delta n b L x - delta n a L x := by
  induction L generalizing c b a with
  | nil => simp [delta]
  | cons i L ih =>
    rw [delta,delta,delta,delta]
    rw [show face (fun M y => c M y - b M y - a M y) i =
        (fun M y => face c i M y - face b i M y - face a i M y) from rfl, ih]
    ring

theorem delta_sq (n : ℕ) (c : Form I) (L : List I) (x : Node I) :
    delta n (delta n c) L x = 0 := by
  induction L generalizing c with
  | nil => simp [delta]
  | cons i L ih =>
    have h : face (delta n c) i =
        (fun M y => liftNode c i n M y - c M y - delta n (face c i) M y) := by
      funext M y
      simp only [face, delta, liftNode]
    rw [delta, h, delta_diff, delta_shift, ih]
    ring

end TransportAudit.Grid
