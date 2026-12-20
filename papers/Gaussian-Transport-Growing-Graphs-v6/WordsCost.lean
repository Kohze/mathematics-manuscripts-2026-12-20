import GraphMass
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E)


omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ]
theorem word_mass (H : Obs V E) (j : ℕ) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) :
    let J := H.I.biUnion G.N
    (∑ a : Word G H j, vmass m (child G H a).I) ≤
      (J.card:ℝ)^(j+1) * vmass m H.I + ((j:ℝ)+1) * (J.card:ℝ)^j * vmass m J := by
  let J := H.I.biUnion G.N
  have eq (i : Fin (j+1)) :
      (∑ a : Word G H j, m (a i).val) = (J.card:ℝ)^j * vmass m J := by
    rw [position_sum i (fun b : ↥J => m b.val)]
    rw [Fintype.card_coe,← sum_subtype J (p := fun b => b ∈ J) (fun _ => Iff.rfl) m]
    rfl
  refine le_trans (sum_le_sum (fun (a : Word G H j) _ =>
    (vmass_union hm H.I (univ.image (fun i => (a i).val))).trans
      (add_le_add_right (vmass_image hm (fun i => (a i).val) univ) _))) ?_
  rw [sum_add_distrib, sum_comm (f := fun (a : Word G H j) i => m (a i).val)]
  simp_rw [eq]
  simp only [Word,J,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc,le_refl]

def factor (K : ℝ) (j : ℕ) := K^(j+1) + ((j:ℝ)+1)*K^j

theorem word_algebra {u K D x y z : ℝ} (j : ℕ) (hu : 0 ≤ u) (hk : 0 ≤ K) (hd : 0 < D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu' : u ≤ K*D) (hz : x + y / D ≤ z) :
    (1/D)^(j+1) * (u^(j+1) * x + ((j:ℝ)+1)*u^j * y) ≤ factor K j * z := by
  have ha (a : ℕ) := pow_le_pow_left₀ hu hu' a
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (ha (j+1)) hx)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha j)
      (by positivity : 0 ≤ (j:ℝ)+1)) hy)) (by positivity : 0 ≤ (1/D)^(j+1))) ?_
  unfold factor
  rw [add_mul _ _ z]
  have h1 := (le_add_of_nonneg_right (div_nonneg hy hd.le)).trans hz
  have h2 := (le_add_of_nonneg_left hx).trans hz
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K^(j+1)))
    (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((j:ℝ)+1)*K^j)))
  exact le_of_eq (by simp only [mul_pow,div_pow,pow_succ]; field_simp; ring)

theorem word_budget (H : Obs V E) {m : V → ℝ} {D K : ℝ} {t n : ℕ} (j : ℕ)
    (ht : t ≤ n) (hm : ∀ i, 0 ≤ m i) (hd : 0 < D) (hk : 0 ≤ K)
    (hsize : ((H.I.biUnion G.N).card:ℝ) ≤ K * D) :
    (∑ a : Word G H j, (1/D)^(j+1) * vmass (spread G.N D m t) (child G H a).I) ≤
      factor K j * vmass (spread G.N D m (n+1)) H.I := by
  have hn := spread_pos G.N hd hm n
  rw [← mul_sum]
  have h : (∑ a : Word G H j, vmass (spread G.N D m t) (child G H a).I) ≤
      ∑ a : Word G H j, vmass (spread G.N D m n) (child G H a).I :=
    sum_le_sum fun a _ => spread_mono G.N hd hm _ ht
  exact (mul_le_mul_of_nonneg_left (h.trans (word_mass G H j hn))
    (by positivity : 0 ≤ (1/D)^(j+1))).trans (word_algebra j (by positivity) hk hd
      (vmass_pos hn _) (vmass_pos hn _) hsize (spread_step G.N hd hm _ n))

#print axioms word_mass
#print axioms word_algebra
#print axioms word_budget
end Kernel
