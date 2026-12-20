import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace CliqueRigidity
variable {V H : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed neighborhoods, including the vertex itself. -/
structure Neighborhoods (V : Type*) (D : ℕ) where
  N : V → Finset V
  self : ∀ i, i ∈ N i
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  size : ∀ i, (N i).card ≤ D

variable {D : ℕ} (G : Neighborhoods V D) (x : V → H)

def full (i : V) : Prop :=
  (G.N i).card = D ∧ ∀ j ∈ G.N i, G.N j = G.N i

def loss (i : V) : ℝ :=
  ((D : ℝ) - (G.N i).card) * ‖x i‖^2 +
    (∑ j ∈ G.N i, ‖x i - x j‖^2) / 2

theorem two_neighbors (u v w : H) (h : ⟪v,w⟫ = 0) :
    ‖u‖^2 ≤ ‖u-v‖^2 + ‖u-w‖^2 := by
  have ha := sq_nonneg ‖u-v-w‖
  rw [norm_sub_sq_real, inner_sub_left, h, norm_sub_sq_real] at ha
  rw [norm_sub_sq_real, norm_sub_sq_real]
  linarith

omit [Fintype V] [DecidableEq V] [InnerProductSpace ℝ H] in
theorem loss_nonneg (i : V) : 0 ≤ loss G x i := by
  have hc : ((G.N i).card : ℝ) ≤ D := Nat.cast_le.mpr (G.size i)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _))
    (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))

omit [Fintype V] [DecidableEq V] in
theorem full_of_link (i : V) (hs : (G.N i).card = D)
    (link : ∀ j ∈ G.N i, ∀ k ∈ G.N i, k ∈ G.N j) : full G i := by
  refine ⟨hs, fun j hj => Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact fun k hk => link j hj k hk
  · rw [hs]; exact G.size j

omit [Fintype V] in
theorem local_gap (orth : ∀ i j, j ∉ G.N i → ⟪x i,x j⟫ = 0)
    (i : V) (bad : ¬ full G i) : ‖x i‖^2 / 2 ≤ loss G x i := by
  have hc : ((G.N i).card : ℝ) ≤ D := Nat.cast_le.mpr (G.size i)
  unfold loss
  by_cases hs : (G.N i).card = D
  · have no := mt (full_of_link G i hs) bad
    push Not at no
    obtain ⟨j,hj,k,hk,hjk⟩ := no
    have ne : j ≠ k := by
      intro h; subst k; exact hjk (G.self j)
    have hsub : ({j,k} : Finset V) ⊆ G.N i := by
      intro a ha
      rcases mem_insert.mp ha with h | h
      · exact h.symm ▸ hj
      · exact (mem_singleton.mp h).symm ▸ hk
    have hu := sum_le_sum_of_subset_of_nonneg (f := fun l => ‖x i-x l‖^2)
      hsub (fun _ _ _ => sq_nonneg _)
    rw [sum_pair ne] at hu
    have hw := two_neighbors (x i) (x j) (x k) (orth _ _ hjk)
    rw [hs, sub_self, zero_mul, zero_add]
    linarith
  · have hl : ((G.N i).card : ℝ) + 1 ≤ D := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne (G.size i) hs)
    have hu : 0 ≤ ∑ j ∈ G.N i, ‖x i-x j‖^2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x i‖)]

theorem exchange (f : V → V → ℝ) :
    ∑ i, ∑ j ∈ G.N i, f i j = ∑ i, ∑ j ∈ G.N i, f j i := by
  have h (i : V) (g : V → ℝ) :
      ∑ j ∈ G.N i, g j = ∑ j, if j ∈ G.N i then g j else 0 := by
    rw [sum_ite_mem, univ_inter]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.symm j i]

omit [DecidableEq V] in
theorem gram (orth : ∀ i j, j ∉ G.N i → ⟪x i,x j⟫ = 0) :
    ‖∑ i, x i‖^2 = ∑ i, ∑ j ∈ G.N i, ⟪x i,x j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  exact (sum_subset (subset_univ (G.N i)) (fun j _ hj => orth i j hj)).symm

theorem accounting (orth : ∀ i j, j ∉ G.N i → ⟪x i,x j⟫ = 0) :
    (∑ i, loss G x i) = (D : ℝ) * (∑ i, ‖x i‖^2) - ‖∑ i, x i‖^2 := by
  have he := exchange G (fun i _ => ‖x i‖^2)
  simp only [sum_const, nsmul_eq_mul] at he
  rw [gram G x orth]
  simp only [loss, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
    sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, sub_mul]
  linarith

open scoped Classical in
theorem graph_gap (orth : ∀ i j, j ∉ G.N i → ⟪x i,x j⟫ = 0) :
    ‖∑ i, x i‖^2 + (∑ i with ¬ full G i, ‖x i‖^2) / 2 ≤
      (D : ℝ) * ∑ i, ‖x i‖^2 := by
  have hg : (∑ i with ¬ full G i, ‖x i‖^2) / 2 ≤ ∑ i, loss G x i := by
    rw [Finset.sum_div]
    refine le_trans (sum_le_sum (fun i hi => local_gap G x orth i (mem_filter.mp hi).2)) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => loss_nonneg G x i)
  rw [accounting G x orth] at hg
  linarith
end CliqueRigidity
#print axioms CliqueRigidity.two_neighbors
#print axioms CliqueRigidity.loss_nonneg
#print axioms CliqueRigidity.full_of_link
#print axioms CliqueRigidity.local_gap
#print axioms CliqueRigidity.exchange
#print axioms CliqueRigidity.gram
#print axioms CliqueRigidity.accounting
#print axioms CliqueRigidity.graph_gap
