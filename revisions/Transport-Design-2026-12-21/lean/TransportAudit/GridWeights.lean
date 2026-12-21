import TransportAudit.GridCover
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card

noncomputable section
namespace TransportAudit.Grid

variable {d b : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

def clip (x : Space (Fin d)) : Space (Fin d) := fun i => min 1 (max 0 (x i))

lemma clip_mem (x : Space (Fin d)) : clip x ∈ unit (Fin d) :=
  ⟨fun _ => le_min zero_le_one (le_max_left _ _),fun _ => min_le_left _ _⟩

lemma clip_on {x : Space (Fin d)} (h : x ∈ unit (Fin d)) : clip x = x := by
  funext i
  exact (congrArg (min 1) (max_eq_right (h.1 i))).trans (min_eq_right (h.2 i))

lemma clip_cont : Continuous (@clip d) :=
  continuous_pi fun i => continuous_const.min (continuous_const.max (continuous_apply i))

abbrev Weights (ι : Type) (d : ℕ) := ι → Space (Fin d) → ℝ

def active (w : Weights ι d) (x : Space (Fin d)) : Finset ι :=
  Finset.univ.filter (fun i => 0 < w i x)

def region (w : Weights ι d) (ε : ℝ) (s : Finset ι) : Set (Space (Fin d)) :=
  {x | (∀ i ∈ s, ∀ j ∈ sᶜ, w j x < w i x) ∧ (∑ j ∈ sᶜ, w j x) < ε}

lemma region_open {w : Weights ι d} (hw : ∀ i, Continuous (w i)) (ε : ℝ) (s : Finset ι) :
    IsOpen (region w ε s) := by
  have he : region w ε s = (⋂ i ∈ s, ⋂ j ∈ sᶜ, {x | w j x < w i x}) ∩
      {x | (∑ j ∈ sᶜ, w j x) < ε} := by
    ext x
    simp [region]
  rw [he]
  refine IsOpen.inter ?_ (isOpen_lt (continuous_finsetSum _ (fun j _ => hw j)) continuous_const)
  exact isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => isOpen_lt (hw j) (hw i)

lemma region_active {w : Weights ι d} {ε : ℝ} (hε : 0 < ε) (x : Space (Fin d))
    (hw : ∀ i, 0 ≤ w i x) : x ∈ region w ε (active w x) := by
  have zero (i : ι) (hi : i ∈ (active w x)ᶜ) : w i x = 0 := by
    have hl : ¬ 0 < w i x := by simpa [active] using hi
    exact le_antisymm (le_of_not_gt hl) (hw i)
  constructor
  · intro i hi j hj
    rw [zero j hj]
    simpa [active] using hi
  · rwa [Finset.sum_eq_zero zero]

lemma region_eq {w : Weights ι d} {ε : ℝ} {x : Space (Fin d)} {s t : Finset ι}
    (hs : x ∈ region w ε s) (ht : x ∈ region w ε t) (h : s.card = t.card) :
    s = t := by
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp
    (fun hx : s ⊆ t => hn (Finset.eq_of_subset_of_card_le hx h.ge))
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp
    (fun hx : t ⊆ s => hn (Finset.eq_of_subset_of_card_le hx h.le).symm)
  exact (hs.1 i hi j (Finset.mem_compl.mpr hj')).not_ge
    (ht.1 j hj i (Finset.mem_compl.mpr hi')).le

end TransportAudit.Grid
