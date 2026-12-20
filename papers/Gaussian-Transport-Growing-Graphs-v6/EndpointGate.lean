import RowSeries
open Finset
noncomputable section
namespace Kernel

def gate (t : ℝ) : ℝ := max 0 (min 1 (2 - 2*t))

theorem gate_nonneg (t : ℝ) : 0 ≤ gate t := le_max_left _ _
theorem gate_le (t : ℝ) : gate t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
theorem gate_cont : Continuous gate := by unfold gate; fun_prop

theorem gate_head (S : LocalShell.Scales) (F : Finset ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i ∈ F, gate (S.s i*b)*(S.s i*b) ≤ 2 := by
  refine le_trans ?_ (LocalShell.head S F b hb)
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_of_le_one_left (mul_nonneg (S.pos i).le hb) (gate_le _)
  · have hg : gate (S.s i*b) = 0 := max_eq_left
      ((min_le_right _ _).trans (by linarith))
    simp [hg]

theorem gate_tail (S : LocalShell.Scales) (F : Finset ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ i ∈ F, (1-gate (S.s i*b))/S.s i ≤ 4*b := by
  have hh := LocalShell.tail S F (2*b) (by positivity)
  rw [sum_filter] at hh
  refine le_trans ?_ (hh.trans_eq (by ring))
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact div_le_div_of_nonneg_right (sub_le_self _ (gate_nonneg _)) (S.pos i).le
  · have hg : gate (S.s i*b) = 1 := by
      unfold gate
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    simp [hg]

def edgeBound (n : ℕ) (b a s : ℝ) :=
  2 * a^n * ((1-gate (s*b))/s) + a^(n+2) * (gate (s*b)*s)

theorem edge_pos (n : ℕ) (b : ℝ) {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    0 ≤ edgeBound n b a s := by
  have := gate_nonneg (s*b)
  have := sub_nonneg.mpr (gate_le (s*b))
  unfold edgeBound
  positivity

theorem edge_sum (S : LocalShell.Scales) (F : Finset ℕ) {b a : ℝ} (hb : 0 ≤ b)
    (ha : 0 ≤ a) (k n : ℕ) :
    b^(k+1) * (∑ i ∈ F, edgeBound n b a (S.s i)) ≤
      10 * (b^(k+1+(n+1)) + a^(k+1+(n+1))) := by
  have hm (x y : ℕ) (he : x+y = k+1+(n+1)) :
      b^x * a^y ≤ b^(k+1+(n+1)) + a^(k+1+(n+1)) := by
    rcases le_total b a with h|h
    · refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h x)
        (pow_nonneg ha y)) ?_
      rw [← pow_add,he]
      exact le_add_of_nonneg_left (by positivity)
    · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha h y)
        (pow_nonneg hb x)) ?_
      rw [← pow_add,he]
      exact le_add_of_nonneg_right (by positivity)
  have hh := mul_le_mul_of_nonneg_left (gate_head S F hb)
    (by positivity : 0 ≤ b^k * a^(n+2))
  have ht := mul_le_mul_of_nonneg_left (gate_tail S F hb)
    (by positivity : 0 ≤ b^(k+1) * (2*a^n))
  have eq : b^(k+1) * (∑ i ∈ F, edgeBound n b a (S.s i)) =
      b^(k+1) * (2*a^n) * (∑ i ∈ F, (1-gate (S.s i*b))/S.s i) +
      b^k * a^(n+2) * (∑ i ∈ F, gate (S.s i*b)*(S.s i*b)) := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold edgeBound
    ring
  rw [eq]
  refine (add_le_add ht hh).trans ?_
  have h := add_le_add (mul_le_mul_of_nonneg_left (hm (k+2) n (by omega))
    (by norm_num : (0:ℝ) ≤ 8)) (mul_le_mul_of_nonneg_left (hm k (n+2) (by omega))
      (by norm_num : (0:ℝ) ≤ 2))
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]

theorem edge_kernel {n M : ℕ} {a s C x y : ℝ} (b : ℝ) (hs : 1 ≤ s) (hc : 0 ≤ C)
    (hx : FitsKernel U M n ((n+1:ℕ):ℝ) s a C x)
    (hy : FitsKernel U M (n+1) ((n+1:ℕ):ℝ) s a C y) :
    (1-gate (s*b))*x + gate (s*b)*y ≤ 2*C*edgeBound n b a s := by
  have hs0 : 0 < s := by linarith
  have ha := hx.2
  obtain ⟨_,_,_,_,hw,_,_,_⟩ := ha
  have ha0 := (norm_nonneg _).trans hw
  have hx' := kernel_cap hs hx
  have hy' := kernel_cap hs hy
  unfold boundAt at hx' hy'
  rw [Real.rpow_natCast] at hx' hy'
  have low := hx'.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity))
  have high := hy'.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity))
  have hg := sub_nonneg.mpr (gate_le (s*b))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left low hg)
    (mul_le_mul_of_nonneg_left high (gate_nonneg (s*b)))) ?_
  unfold edgeBound
  have aux : 0 ≤ 2*C*a^n * (1-gate (s*b))/s := by positivity
  refine le_trans (le_add_of_nonneg_right aux) (le_of_eq ?_)
  simp only [mul_pow,pow_succ]
  field_simp
  ring

#print axioms gate_nonneg
#print axioms gate_le
#print axioms gate_cont
#print axioms gate_head
#print axioms gate_tail
#print axioms edge_pos
#print axioms edge_sum
#print axioms edge_kernel
end Kernel
