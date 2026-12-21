import TransportAudit.GridDelta

noncomputable section
namespace TransportAudit.Grid

variable {I : Type} [DecidableEq I]

def collect (n : ℕ) (i : I) (c : Form I) : Form I :=
  fun L x => ∑ r ∈ Finset.range n, c L (step x i r)

def box (n : ℕ) (c : Form I) : Form I
| [], x => c [] x
| i::L, x => ∑ r ∈ Finset.range n, box n (face c i) L (step x i r)

lemma delta_collect (n : ℕ) (i : I) (c : Form I) (L : List I) (x : Node I) :
    delta n (collect n i c) L x = collect n i (delta n c) L x := by
  induction L generalizing c with
  | nil => simp [delta, collect]
  | cons j L ih =>
    rw [delta, show face (collect n i c) j = collect n i (face c j) from rfl, ih]
    simp only [collect, delta, Finset.sum_sub_distrib]
    simp only [step_comm x j i n]

lemma box_shift (n : ℕ) (c : Form I) (i : I) (m : ℕ) (L : List I) (x : Node I) :
    box n (liftNode c i m) L x = box n c L (step x i m) := by
  induction L generalizing c x with
  | nil => rfl
  | cons j L ih =>
    rw [box, box, show face (liftNode c i m) j = liftNode (face c j) i m from rfl]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih, step_comm]

lemma box_diff (n : ℕ) (c b a : Form I) (L : List I) (x : Node I) :
    box n (fun M y => c M y - b M y - a M y) L x =
      box n c L x - box n b L x - box n a L x := by
  induction L generalizing c b a x with
  | nil => rfl
  | cons i L ih =>
    rw [box, box, box, box]
    rw [show face (fun M y => c M y - b M y - a M y) i =
        (fun M y => face c i M y - face b i M y - face a i M y) from rfl]
    simp only [ih, Finset.sum_sub_distrib]

lemma telescope (g : ℕ → ℤ) (n : ℕ) :
    (∑ r ∈ Finset.range n, (g (r+1) - g r)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Summing the fine differences over a box gives its oriented boundary. -/
theorem box_delta (n : ℕ) (c : Form I) (L : List I) (x : Node I) :
    box n (delta 1 c) L x = delta n (box n c) L x := by
  induction L generalizing c x with
  | nil => rfl
  | cons i L ih =>
    have h : face (delta 1 c) i =
        (fun M y => liftNode c i 1 M y - c M y - delta 1 (face c i) M y) := by
      funext M y
      simp only [face, delta, liftNode]
    rw [box, h, delta]
    rw [show face (box n c) i = collect n i (box n (face c i)) by
      funext M y; simp only [face,box,collect], delta_collect]
    simp only [box_diff, box_shift, ih, step_same]
    rw [Finset.sum_sub_distrib, telescope (fun r => box n c L (step x i r)), step_zero]
    rfl

end TransportAudit.Grid
