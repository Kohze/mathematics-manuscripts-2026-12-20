import TransportAudit.GridReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace TransportAudit.Grid

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def good (s : Finset ι) (V : ι → ℝ) (D : ℝ) := s.filter (fun i => V i ≤ D)

lemma good_bad {s : Finset ι} {w V : ι → ℝ} {D ε : ℝ} (hd : 0 < D)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ V i)
    (h : ∑ i, w i * V i ≤ ε * D) (hs : ∑ i ∈ sᶜ, w i ≤ ε) :
    ∑ i ∈ (good s V D)ᶜ, w i ≤ 2*ε := by
  let L := Finset.univ.filter (fun i => D < V i)
  have he : (good s V D)ᶜ = sᶜ ∪ L := by
    ext i
    simp [good,L,imp_iff_not_or]
  have hl : ∑ i ∈ L, w i ≤ ε := by
    apply le_of_mul_le_mul_right _ hd
    rw [Finset.sum_mul]
    refine le_trans (b := ∑ i ∈ L, w i * V i) ?_ ?_
    · exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2.le (hw i)
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
        (fun i _ _ => mul_nonneg (hw i) (hv i))).trans h
  have hc : 0 ≤ ∑ i ∈ sᶜ ∩ L, w i := Finset.sum_nonneg fun i _ => hw i
  rw [he]
  linarith only [Finset.sum_union_inter (s₁:=sᶜ) (s₂:=L) (f:=w),hs,hl,hc]

lemma second_bound {w u : ι → ℝ} {D M ε S : ℝ} (c : Finset ι)
    (hd : 0 ≤ D) (he : 0 ≤ ε) (hk : 8*M*ε ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (h2 : ∑ i, w i * u i^2 = S) (h4 : ∑ i, w i * u i^4 ≤ M*S^2)
    (hb : ∑ i ∈ cᶜ, w i ≤ 2*ε) (hg : ∀ i ∈ c, u i^2 ≤ D) :
    S ≤ 2*D := by
  have hs : 0 ≤ S := h2 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hf : ∑ i ∈ cᶜ, w i * u i^4 ≤ M*S^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ cᶜ)
      (fun i _ _ => mul_nonneg (hw i) (by positivity))).trans h4
  have hc : ∑ i ∈ c, w i * u i^2 ≤ D := by
    calc
      _ ≤ ∑ i ∈ c, w i * D := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hg i hi) (hw i)
      _ ≤ ∑ i, w i * D := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hw i) hd)
      _ = D := by rw [← Finset.sum_mul,hn,one_mul]
  have hsq : (∑ i ∈ cᶜ, w i * u i^2)^2 ≤ (S/2)^2 := by
    calc
      _ ≤ (∑ i ∈ cᶜ, w i) * (∑ i ∈ cᶜ, w i * u i^4) := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hw i)
          (fun i _ => mul_nonneg (hw i) (by positivity))
        intro i _
        exact le_of_eq (by ring)
      _ ≤ 2*ε * (M*S^2) := mul_le_mul hb hf
        (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg S)]
  have he' : ∑ i ∈ cᶜ, w i * u i^2 ≤ S/2 := by nlinarith
  linarith only [Finset.sum_add_sum_compl c (fun i => w i * u i^2),hc,he',h2]

end TransportAudit.Grid
