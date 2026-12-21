import TransportAudit.GridDegree
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace TransportAudit.Grid

variable {I A : Type}

abbrev Space (I : Type) := I → ℝ
def unit (I : Type) : Set (Space I) := Set.Icc 0 1
def pt (n : ℕ) (x : Node I) : Space I := fun i => x i / (n : ℝ)

lemma pt_mem {n : ℕ} (hn : 0 < n) {x : Node I} (hx : ∀ i, x i ≤ n) :
    pt n x ∈ unit I := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro j
    change 0 ≤ (x j : ℝ) / n
    positivity
  · intro j
    change (x j : ℝ) / n ≤ 1
    rw [div_le_one hn']
    exact_mod_cast hx j

variable [Fintype I]

lemma grid_close {n : ℕ} (hn : 0 < n) {x y : Node I}
    (h : ∀ j, x j ≤ y j ∧ y j ≤ x j + 1) :
    dist (pt n y) (pt n x) ≤ 1 / (n : ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  have hlo : (x j : ℝ) ≤ y j := by exact_mod_cast (h j).1
  have hup : (y j : ℝ) ≤ x j + 1 := by exact_mod_cast (h j).2
  rw [Real.dist_eq]
  unfold pt
  rw [← sub_div,abs_div,abs_of_nonneg (sub_nonneg.mpr hlo),
    abs_of_pos (show (0:ℝ) < n by exact_mod_cast hn)]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Each open set has its own assigned axis. Intersecting sets assigned
the same axis must coincide. Some member meets its opposite faces. -/
theorem colored_cover (U : A → Set (Space I)) (col : A → I)
    (ho : ∀ a, IsOpen (U a)) (hc : unit I ⊆ ⋃ a, U a)
    (hs : ∀ a b, col a = col b → ∀ x, x ∈ U a → x ∈ U b → U a = U b) :
    ∃ a, (∃ x ∈ U a, x (col a) = 0) ∧ (∃ x ∈ U a, x (col a) = 1) := by
  classical
  by_contra hn
  obtain ⟨δ,hδ,hl⟩ := lebesgue_number_lemma_of_metric
    (show IsCompact (unit I) from isCompact_Icc) ho hc
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hδ
  let n := m+1
  have hp : 0 < n := Nat.succ_pos _
  have hn' : 1 / (n : ℝ) < δ := by simpa [n] using hm
  let high (a : A) := ∃ x ∈ U a, x (col a) = 1
  let P (i : I) (x : Space I) := x i = 1 ∨ ∃ a, col a = i ∧ x ∈ U a ∧ high a
  let f (i : I) (x : Node I) : ℤ := if P i (pt n x) then 1 else 0
  have ends : Ends n f := by
    constructor
    · intro i x hx
      have ht : pt n x i = 0 := by simp [pt,hx]
      unfold f
      apply ite_eq_right
      rintro (he|⟨a,ha,hm',hq⟩)
      · exact zero_ne_one (ht.symm.trans he)
      · exact hn ⟨a,⟨_,hm',by rwa [ha]⟩,hq⟩
    · intro i x hx
      exact ite_eq_left (.inl (by simp [pt, hx, hp.ne']))
  obtain ⟨x,hx,hvar⟩ := full_cell ends
  obtain ⟨a,ha⟩ := hl _ (pt_mem hp (fun i => (hx i).le))
  have near (y : Node I) (hy : ∀ j, x j ≤ y j ∧ y j ≤ x j + 1) : pt n y ∈ U a :=
    ha (Metric.mem_ball.mpr ((grid_close hp hy).trans_lt hn'))
  have agrees (y : Node I) (hy : pt n y ∈ U a) : P (col a) (pt n y) ↔ high a := by
    constructor
    · rintro (e|⟨b,hb,hb',z,hz,he⟩)
      · exact ⟨_,hy,e⟩
      · exact ⟨z,by rwa [hs a b hb.symm _ hy hb'],by rwa [← hb]⟩
    · exact fun h => .inr ⟨a,rfl,hy,h⟩
  obtain ⟨y,z,hy,hz,hne⟩ := hvar (col a)
  exact hne (by simp only [f,agrees y (near y hy),agrees z (near z hz)])

end TransportAudit.Grid
