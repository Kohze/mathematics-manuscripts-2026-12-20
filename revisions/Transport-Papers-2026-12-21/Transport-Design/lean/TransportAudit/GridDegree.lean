import TransportAudit.GridFaces
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Dedup

noncomputable section
namespace TransportAudit.Grid

variable {I : Type} [DecidableEq I]

theorem degree {n : ℕ} {f : I → Node I → ℤ} (hf : Ends n f)
    (L : List I) (x : Node I) (nd : L.Nodup) (hx : ∀ i ∈ L, x i = 0) :
    box n (cup f L) L x = 1 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp nd
    have hz := hx i (by simp)
    have hxL (j : I) (hj : j ∈ L) := hx j (List.mem_cons_of_mem _ hj)
    have hx' (j : I) (hj : j ∈ L) : step x i n j = 0 := by
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [step, hn, hxL _ hj]
    let c := times (f i) (cup f L)
    have hc : delta n (face (box n c) i) L x = 0 := by
      apply delta_null _ _ _ _ hL hxL
      intro j hj K hs hK hk y hy
      have hj' : j ≠ i := by rintro rfl; contradiction
      have hk' : j ∉ i::K := by simp [hj', hk]
      have hnd : (i::K).Nodup := List.nodup_cons.mpr ⟨fun h => hi (hs h),hK⟩
      change box n c (i::K) y = 0
      apply box_zero _ _ _ _ hnd
      intro z h
      have hjz : z j = y j := by simpa [hk'] using h j
      have he : z j = 0 ∨ z j = n := by rwa [hjz]
      unfold c times
      rw [face_cup hf L _ _ hnd hj hk' he, mul_zero]
    rw [cup, box_delta,delta,hc,sub_zero]
    rw [box_mul n _ _ L _ 1 hi (fun y hy => hf.high i y (hy.trans (by simp [step,hz]))),
      box_mul n _ _ L _ 0 hi (fun y hy => hf.low i y (hy.trans hz)),
      one_mul,zero_mul,sub_zero]
    exact ih _ hL hx'

/-- The fully varying cell lemma for an arbitrary finite set of axes. -/
theorem full_cell [Fintype I] {n : ℕ} {f : I → Node I → ℤ} (hf : Ends n f) :
    ∃ x : Node I, (∀ i, x i < n) ∧ ∀ i,
      ∃ y z : Node I, (∀ j, x j ≤ y j ∧ y j ≤ x j + 1) ∧
        (∀ j, x j ≤ z j ∧ z j ≤ x j + 1) ∧ f i y ≠ f i z := by
  let L : List I := Finset.univ.toList
  have hm (i : I) : i ∈ L := by simp [L]
  have hn : L.Nodup := Finset.nodup_toList _
  have h := degree hf L (fun _ => 0) hn (fun i _ => rfl)
  obtain ⟨x,hx,hv⟩ := box_witness _ _ _ _ hn (ne_zero_of_eq_one h)
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · simpa [hm] using hx i
  · obtain ⟨y,z,hy,hz,hne⟩ := varies _ _ _ _ hn hv i (hm i)
    refine ⟨y,z,fun j => ?_,fun j => ?_,hne⟩
    · rcases hy j with hh|⟨_,hh⟩ <;> omega
    · rcases hz j with hh|⟨_,hh⟩ <;> omega

end TransportAudit.Grid
