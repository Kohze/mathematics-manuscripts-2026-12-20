import TransportAudit.FiveRoots

noncomputable section
namespace TransportAudit.Five

open Matrix

def lift : I → Vec ℝ :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![-1,0,0]]

lemma observed (r : ℝ) (i : I) : nodes r i = support r ⬝ᵥ lift i := by
  fin_cases i <;> simp [nodes, support, lift, dotProduct, Fin.sum_univ_succ, sq]

def covariance (p : Point) (v : I → Vec ℝ) : Mat ℝ :=
  fun i j => (∑ k, p k * v k i * v k j) -
    (∑ k, p k * v k i) * (∑ k, p k * v k j)

set_option maxHeartbeats 600000 in
lemma lifted_cov (x : Point) : covariance (prob x) lift = cov x := by
  ext i j
  unfold covariance
  rw [sum_five, sum_five, sum_five]
  fin_cases i <;> fin_cases j <;> simp [cov, prob, lift] <;> ring_nf <;> simp

lemma distinct {r : ℝ} (hr : r^3 = r + 1) (h1 : 1 < r) :
    Function.Injective (nodes r) := by
  have ha : 0 < r*r - 1 := by nlinarith
  have hb : r*r - 1 < 1 := by
    have hc : r * (r*r - 1) = 1 := by linarith
    nlinarith
  have hd : r < r*r := by nlinarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nodes] <;> linarith

lemma variance_pos {p a : Point} (hp : ∀ i, 0 < p i) (ha : Function.Injective a) :
    0 < moment p a 2 := by
  have ht : ∃ i, a i ≠ mean p a := by
    by_contra! h
    exact (by decide : (0 : I) ≠ 1) (ha ((h 0).trans (h 1).symm))
  obtain ⟨i,hi⟩ := ht
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

end TransportAudit.Five
