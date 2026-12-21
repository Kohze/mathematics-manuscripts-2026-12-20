import TransportAudit.GridVariation
import TransportAudit.GridBox
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace TransportAudit.Grid

variable {I : Type} [DecidableEq I]

/-- With axes in K, each index in the box sum lies between x and x+n.
All other coordinates stay at their base values. -/
def cellStart (x : Node I) (K : List I) (n : ℕ) (y : Node I) : Prop :=
  ∀ i, if i ∈ K then x i ≤ y i ∧ y i < x i + n else y i = x i

lemma box_witness (n : ℕ) (c : Form I) (K : List I) (x : Node I) (nd : K.Nodup)
    (h : box n c K x ≠ 0) : ∃ y, cellStart x K n y ∧ c K y ≠ 0 := by
  induction K generalizing c x with
  | nil => exact ⟨x,by simp [cellStart],h⟩
  | cons i K ih =>
    rw [box] at h
    obtain ⟨r,hr,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hi,hK⟩ := List.nodup_cons.mp nd
    obtain ⟨y,hy,hn⟩ := ih (face c i) _ hK hc
    refine ⟨y,?_,hn⟩
    intro j
    have hj := hy j
    by_cases e : j = i
    · subst j
      simp only [hi,ite_false,step,ite_true] at hj
      simp [hj,Finset.mem_range.mp hr]
    · simpa [e,step] using hj

lemma box_zero (n : ℕ) (c : Form I) (K : List I) (x : Node I) (nd : K.Nodup)
    (h : ∀ y, cellStart x K n y → c K y = 0) : box n c K x = 0 := by
  by_contra hn
  obtain ⟨y,hy,hc⟩ := box_witness n c K x nd hn
  exact hc (h y hy)

lemma box_mul (n : ℕ) (g : Node I → ℤ) (c : Form I) (K : List I)
    (x : Node I) (b : ℤ) {i : I} (hi : i ∉ K) (h : ∀ y, y i = x i → g y = b) :
    box n (times g c) K x = b * box n c K x := by
  induction K generalizing c x with
  | nil => change g x * c [] x = b * c [] x
           rw [h _ rfl]
  | cons j K ih =>
    obtain ⟨hj,hK⟩ := by simpa using hi
    rw [box, box, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply ih (face c j) _ hK
    intro y hy
    exact h y (by simpa [step,hj] using hy)

structure Ends (n : ℕ) (f : I → Node I → ℤ) : Prop where
  low : ∀ i x, x i = 0 → f i x = 0
  high : ∀ i x, x i = n → f i x = 1

lemma face_cup {n : ℕ} {f : I → Node I → ℤ} (hf : Ends n f)
    (L K : List I) (x : Node I) (nd : K.Nodup)
    {i : I} (hi : i ∈ L) (hk : i ∉ K) (he : x i = 0 ∨ x i = n) :
    cup f L K x = 0 := by
  by_contra hn
  obtain ⟨y,z,hy,hz,hne⟩ := varies f L K x nd hn i hi
  have h1 : y i = x i := (hy i).resolve_right (fun h => hk h.1)
  have h2 : z i = x i := (hz i).resolve_right (fun h => hk h.1)
  rcases he with e|e
  · exact hne ((hf.low i y (h1.trans e)).trans (hf.low i z (h2.trans e)).symm)
  · exact hne ((hf.high i y (h1.trans e)).trans (hf.high i z (h2.trans e)).symm)

lemma delta_null (n : ℕ) (c : Form I) (L : List I) (x : Node I) (nd : L.Nodup)
    (hx : ∀ i ∈ L, x i = 0)
    (h : ∀ i ∈ L, ∀ K : List I, K ⊆ L → K.Nodup → i ∉ K →
      ∀ y : Node I, y i = 0 ∨ y i = n → c K y = 0) :
    delta n c L x = 0 := by
  induction L generalizing c with
  | nil => rfl
  | cons j L ih =>
    obtain ⟨hj,hL⟩ := List.nodup_cons.mp nd
    have hz := hx j (by simp)
    rw [delta, h j (by simp) L (by simp) hL hj _ (.inr (by simp [step,hz])),
      h j (by simp) L (by simp) hL hj _ (.inl hz)]
    have hi := ih (face c j) hL (fun i hi => hx i (by simp [hi]))
    rw [sub_self, zero_sub, neg_eq_zero]
    apply hi
    intro i hi K hs hK hk y hy
    have hn : i ≠ j := by rintro rfl; contradiction
    exact h i (by simp [hi]) (j::K) (List.cons_subset_cons _ hs)
      (List.nodup_cons.mpr ⟨fun h => hj (hs h),hK⟩) (by simp [hn,hk]) y hy

end TransportAudit.Grid
