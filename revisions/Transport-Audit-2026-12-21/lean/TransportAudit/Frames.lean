import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Symplectic obstructions for the matrix recursion in Projection Loss.
    All computations, including span and parity, take place over the integers. -/
namespace TransportAudit.Frames
open Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]

abbrev Mat (d : Type*) := Matrix d d ℤ
abbrev Frame (d : Type*) := Mat d × Mat d

def form (z w : Frame d) : Mat d := z.1ᵀ * w.2 - z.2ᵀ * w.1
def nextFrame (z w : Frame d) (A : Mat d) : Frame d := (z.1 * A + w.1, z.2 * A + w.2)

def test (z : Frame d) (u v : d → ℤ) := z.1ᵀ *ᵥ v - z.2ᵀ *ᵥ u

structure Good (z w : Frame d) : Prop where
  iso : form z z = 0
  prev : form w w = 0
  cross : form z w = 1 ∨ form z w = -1
  span : ∀ u v : d → ℤ, ∃ a b : d → ℤ,
    z.1 *ᵥ a + w.1 *ᵥ b = u ∧ z.2 *ᵥ a + w.2 *ᵥ b = v

lemma initial : Good ((1,0) : Frame d) (0,1) := by
  refine ⟨by simp [form], by simp [form], Or.inl (by simp [form]), ?_⟩
  intro u v
  exact ⟨u,v,by simp⟩

omit [DecidableEq d] in
lemma reversed (z w : Frame d) : form w z = -(form z w)ᵀ := by
  simp [form, transpose_mul]

omit [DecidableEq d] in
lemma left (z w t : Frame d) (A : Mat d) :
    form (nextFrame z w A) t = Aᵀ * form z t + form w t := by
  simp only [form, nextFrame, transpose_add, transpose_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  abel

omit [DecidableEq d] in
lemma right (z w t : Frame d) (A : Mat d) :
    form t (nextFrame z w A) = form t z * A + form t w := by
  simp only [form, nextFrame, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem advance {z w : Frame d} (h : Good z w) {A : Mat d} (hs : Aᵀ = A) :
    Good (nextFrame z w A) z := by
  refine ⟨?_, h.iso, ?_, ?_⟩
  · rw [left, right, right, h.iso, h.prev, reversed z w, hs]
    rcases h.cross with c|c <;> simp [c]
  · rw [left, h.iso, reversed z w]
    rcases h.cross with c|c <;> simp [c]
  · intro u v
    obtain ⟨a,b,rfl,rfl⟩ := h.span u v
    refine ⟨b,a-A *ᵥ b, ?_, ?_⟩ <;>
      simp only [nextFrame, add_mulVec, mulVec_sub, mulVec_mulVec] <;> abel

omit [DecidableEq d] in
lemma testLinear (z w : Frame d) (a b : d → ℤ) :
    test z (z.1 *ᵥ a + w.1 *ᵥ b) (z.2 *ᵥ a + w.2 *ᵥ b) =
    form z z *ᵥ a + form z w *ᵥ b := by
  simp only [test, form, mulVec_add, sub_mulVec, mulVec_mulVec]
  abel

theorem obstruction {z w : Frame d} (h : Good z w) (u v : d → ℤ) :
    test z u v = 0 ↔ ∃ a, z.1 *ᵥ a = u ∧ z.2 *ᵥ a = v := by
  constructor
  · obtain ⟨a,b,rfl,rfl⟩ := h.span u v
    intro ht
    rw [testLinear, h.iso, zero_mulVec, zero_add] at ht
    have hb : b = 0 := by
      rcases h.cross with c|c <;> simpa [c, neg_mulVec] using ht
    exact ⟨a,by simp [hb]⟩
  · rintro ⟨a,rfl,rfl⟩
    simpa [h.iso] using testLinear z w a 0

def frames (A : ℕ → Mat d) : ℕ → Frame d × Frame d
  | 0 => ((1,0),(0,1))
  | n+1 => let (z,w) := frames A n; (nextFrame z w (A n),z)

theorem allFrames (A : ℕ → Mat d) (hs : ∀ n, (A n)ᵀ = A n) (n : ℕ) :
    Good (frames A n).1 (frames A n).2 := by
  induction n with
  | zero => exact initial
  | succ n ih => exact advance ih (hs n)

def AllOdd (u : d → ℤ) := ∀ i, ∃ a : ℤ, u i = a+a+1

omit [DecidableEq d] in
lemma oddStep (z w : Frame d) (A : Mat d) (u v : d → ℤ)
    (even : ∃ B, A = B+B) (hw : AllOdd (test w u v)) :
    AllOdd (test (nextFrame z w A) u v) := by
  obtain ⟨B,rfl⟩ := even
  have he : test (nextFrame z w (B+B)) u v =
      (Bᵀ *ᵥ test z u v + Bᵀ *ᵥ test z u v) + test w u v := by
    simp only [test, nextFrame, transpose_add, transpose_mul, add_mulVec, mulVec_sub,
      mulVec_mulVec, Matrix.add_mul]
    abel
  rw [he]
  intro i
  obtain ⟨a,ha⟩ := hw i
  refine ⟨(Bᵀ *ᵥ test z u v) i + a, ?_⟩
  simp only [Pi.add_apply, ha]
  ring

/-- Twice a new half-lattice point has odd coordinates in both blocks.
    Its pairing with every frame has odd coordinates as well. -/
theorem parity (A : ℕ → Mat d) (even : ∀ n, ∃ B, A n = B+B) (u v : d → ℤ)
    (hu : AllOdd u) (hv : AllOdd v) (n : ℕ) :
    AllOdd (test (frames A n).1 u v) ∧ AllOdd (test (frames A n).2 u v) := by
  induction n with
  | zero =>
    simp only [frames, test, transpose_one, transpose_zero, zero_mulVec, one_mulVec,
      sub_zero, zero_sub]
    refine ⟨hv, ?_⟩
    intro i
    obtain ⟨a,ha⟩ := hu i
    exact ⟨-a-1, by simp only [Pi.neg_apply, ha]; ring⟩
  | succ n ih => exact ⟨oddStep _ _ _ u v (even n) ih.2, ih.1⟩

theorem halfObstruction (A : ℕ → Mat d) (even : ∀ n, ∃ B, A n = B+B) (u v : d → ℤ)
    (hu : AllOdd u) (hv : AllOdd v) (n : ℕ) (i : d) : test (frames A n).1 u v i ≠ 0 := by
  obtain ⟨a,ha⟩ := (parity A even u v hu hv n).1 i
  omega

/-- Coordinatewise version of (19) before taking the Euclidean norm. -/
theorem integralGap {z w : Frame d} (h : Good z w) (u v : d → ℤ)
    (out : ¬∃ a, z.1 *ᵥ a = u ∧ z.2 *ᵥ a = v) :
    ∃ i, 1 ≤ (test z u v i).natAbs := by
  by_contra ht
  apply out
  apply (obstruction h u v).mp
  funext i
  have hn : ¬1 ≤ (test z u v i).natAbs := fun h' => ht ⟨i,h'⟩
  change test z u v i = 0
  omega

/-- Slope increment with explicit inverse identities, over any commutative ring.
    In the application C is the inverse transpose of P and D the inverse of P'. -/
theorem slope {R : Type*} [CommRing R] (P Q P' Q' T S C D : Matrix d d R)
    (hc : C * Pᵀ = 1) (hd : P' * D = 1) (hq : T * P = Q)
    (hq' : S * P' = Q') (sym : Tᵀ = T) :
    S - T = C * (Pᵀ * Q' - Qᵀ * P') * D := by
  rw [← hq, ← hq', transpose_mul, sym, Matrix.mul_sub, Matrix.sub_mul]
  simp only [← Matrix.mul_assoc, hc, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hd, Matrix.mul_one]

end TransportAudit.Frames
