import SupportMoments
open Finset
noncomputable section
namespace Kernel
variable {V : Type*}

def vmass (m : V → ℝ) (I : Finset V) := ∑ i ∈ I, m i
def spread (N : V → Finset V) (D : ℝ) (m : V → ℝ) : ℕ → V → ℝ
  | 0 => m
  | n+1 => fun i => spread N D m n i + vmass (spread N D m n) (N i) / D

variable {N : V → Finset V} {D : ℝ} {m : V → ℝ}

theorem vmass_pos (hm : ∀ i, 0 ≤ m i) (I : Finset V) : 0 ≤ vmass m I :=
  sum_nonneg fun i _ => hm i

theorem spread_pos (N : V → Finset V) (hd : 0 < D) (hm : ∀ i, 0 ≤ m i)
    (n : ℕ) (i : V) : 0 ≤ spread N D m n i := by
  induction n generalizing i with
  | zero => exact hm i
  | succ n ih => exact add_nonneg (ih i) (div_nonneg (vmass_pos ih _) hd.le)

theorem spread_mono (N : V → Finset V) (hd : 0 < D) (hm : ∀ i, 0 ≤ m i)
    (I : Finset V) : Monotone (fun n => vmass (spread N D m n) I) := by
  apply monotone_nat_of_le_succ
  intro n
  exact sum_le_sum fun i _ => le_add_of_nonneg_right
    (div_nonneg (vmass_pos (spread_pos N hd hm n) (N i)) hd.le)

theorem vmass_union [DecidableEq V] (hm : ∀ i, 0 ≤ m i) (I J : Finset V) :
    vmass m (I ∪ J) ≤ vmass m I + vmass m J :=
  (le_add_of_nonneg_right (vmass_pos hm (I ∩ J))).trans_eq sum_union_inter

theorem vmass_neighbors [DecidableEq V] (N : V → Finset V) (hm : ∀ i, 0 ≤ m i)
    (I : Finset V) : vmass m (I.biUnion N) ≤ ∑ i ∈ I, vmass m (N i) := by
  induction I using Finset.induction_on with
  | empty => simp [vmass]
  | @insert i t hi ih =>
    rw [show (insert i t).biUnion N = N i ∪ t.biUnion N by ext; simp, sum_insert hi]
    exact (vmass_union hm _ _).trans (add_le_add_right ih _)

theorem vmass_image [DecidableEq V] {α : Type*} (hm : ∀ i, 0 ≤ m i)
    (a : α → V) (I : Finset α) : vmass m (I.image a) ≤ ∑ i ∈ I, m (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [vmass]
  | @insert i t hi ih =>
    rw [image_insert,sum_insert hi,← singleton_union]
    apply (vmass_union hm _ _).trans
    simpa [vmass] using add_le_add_right ih (m (a i))

theorem spread_step [DecidableEq V] (N : V → Finset V) (hd : 0 < D)
    (hm : ∀ i, 0 ≤ m i) (I : Finset V) (n : ℕ) :
    vmass (spread N D m n) I + vmass (spread N D m n) (I.biUnion N) / D ≤
      vmass (spread N D m (n+1)) I := by
  have hh := div_le_div_of_nonneg_right (vmass_neighbors N (spread_pos N hd hm n) I) hd.le
  simpa only [vmass,spread,sum_add_distrib,sum_div] using
    add_le_add_right hh (vmass (spread N D m n) I)

theorem total_step [Fintype V] (hm : ∀ i, 0 ≤ m i)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j) (deg : ∀ i, ((N i).card:ℝ) ≤ D) :
    (∑ i, vmass m (N i)) ≤ D * vmass m univ := by
  classical
  have eq (i : V) : vmass m (N i) = ∑ j : V, if j ∈ N i then m j else 0 := by
    rw [← sum_filter]
    simp [vmass]
  simp_rw [eq]
  rw [sum_comm,vmass,mul_sum]
  apply sum_le_sum
  intro i _
  simp_rw [sym _ i]
  rw [← sum_filter]
  simpa using mul_le_mul_of_nonneg_right (deg i) (hm i)

theorem total_spread [Fintype V] (hd : 0 < D) (hm : ∀ i, 0 ≤ m i)
    (sym : ∀ i j, j ∈ N i ↔ i ∈ N j) (deg : ∀ i, ((N i).card:ℝ) ≤ D)
    (n : ℕ) : vmass (spread N D m n) univ ≤ 2^n * vmass m univ := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    have h := total_step (spread_pos N hd hm n) sym deg
    rw [vmass,spread,sum_add_distrib,← sum_div,pow_succ]
    have h' := (div_le_iff₀ hd).mpr (h.trans_eq (mul_comm _ _))
    unfold vmass at ih h' ⊢
    linarith

theorem degree_bound [DecidableEq V] (hd : 0 < D) (deg : ∀ i, ((N i).card:ℝ) ≤ D)
    {I : Finset V} {K : ℝ} (hi : (I.card:ℝ) ≤ K) :
    ((I.biUnion N).card:ℝ) ≤ K * D := by
  calc
    _ ≤ ((∑ i ∈ I, (N i).card : ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ i ∈ I, ((N i).card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _ ∈ I, D := sum_le_sum fun i _ => deg i
    _ ≤ K*D := by simpa using mul_le_mul_of_nonneg_right hi hd.le
theorem position_sum {β : Type*} [Fintype β] {j : ℕ} (i : Fin (j+1)) (g : β → ℝ) :
    (∑ a : Fin (j+1) → β, g (a i)) = (Fintype.card β:ℝ)^j * ∑ b, g b := by
  let e := (Equiv.swap (0:Fin (j+1)) i).arrowCongr (Equiv.refl β)
  have eq := e.sum_comp (fun a => g (a 0))
  simp [e,Equiv.arrowCongr_apply] at eq
  rw [eq,← (Fin.consEquiv (fun _ : Fin (j+1) => β)).sum_comp (fun a => g (a 0)),
    Fintype.sum_prod_type]
  simp [Fin.consEquiv, Finset.mul_sum]

#print axioms vmass_pos
#print axioms spread_pos
#print axioms spread_mono
#print axioms vmass_union
#print axioms vmass_neighbors
#print axioms vmass_image
#print axioms spread_step
#print axioms total_step
#print axioms total_spread
#print axioms degree_bound
#print axioms position_sum
end Kernel
