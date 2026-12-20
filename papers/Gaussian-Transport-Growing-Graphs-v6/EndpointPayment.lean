import EndpointCharge
import EndpointCenter
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


variable (S : LocalShell.Scales) (p : ℕ) (D : ℝ) (w : (V → E) → ℝ)

def nearAvg (H : Obs V E) := avg A (H.I.biUnion G.N) D

def mainPay (H : Obs V E) (n i : ℕ) (z : V → E) :=
  ‖read H z - mean G H‖ * (2 * edgeBound n (radius G A p H.I z)
    (nearAvg G A D H z) (S.s i)) * w z

def lastPay (H : Obs V E) {n : ℕ} (a : Word G H n) (i : ℕ) (z : V → E) :=
  let Z := lastWord G A p (S.s i) H a
  ((if i = 0 then ‖read (child G H a) z‖ else 0) +
    2 * (S.s i * ‖read Z z - mean G Z‖) * nearAvg G A D (child G H a) z) * w z

variable {p D w}

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem main_cont (hw : Continuous w) (H : Obs V E) (n i : ℕ) :
    Continuous (mainPay G A S p D w H n i) := by
  have := gate_cont
  have := radius_cont G A p H.I
  have := read_cont H
  have := A.cont
  unfold mainPay edgeBound nearAvg avg
  fun_prop

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem last_cont (hw : Continuous w) (H : Obs V E) {n : ℕ} (a : Word G H n) (i : ℕ) :
    Continuous (lastPay G A S p D w H a i) := by
  have := read_cont (child G H a)
  have := read_cont (lastWord G A p (S.s i) H a)
  have := A.cont
  unfold lastPay nearAvg avg
  split_ifs <;> fun_prop

theorem main_sum (F : Finset ℕ) (H : Obs V E) {k n : ℕ} {C : ℝ}
    (he : p = k+1+(n+1)) (hc : 0 ≤ C) (hd : 0 < D) (hw : ∀ z, 0 ≤ w z)
    (h : Controlled G A p H (k+1) C) (z : V → E) :
    ∑ i ∈ F, mainPay G A S p D w H n i z ≤
      6*(10*C) * (radius G A p H.I z ^ p + nearAvg G A D H z ^ p) * w z := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : ((k+1:ℕ):ℝ) ≤ p := Nat.cast_le.mpr (by omega)
  have hb := rad_pos G A p H.I z
  have ha : 0 ≤ nearAvg G A D H z := avg_pos A _ hd _
  have hx := centering G A H hp hk hc h z
  have hh := edge_sum S F hb ha k n
  rw [← he] at hh
  unfold mainPay
  rw [← sum_mul,← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  refine le_trans (mul_le_mul_of_nonneg_right hx (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => edge_pos _ _ ha (S.pos i)))) ?_
  have h' := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6*C)
  exact le_trans (le_of_eq (by ring)) (h'.trans_eq (by ring))

theorem terminal_sum (F : Finset ℕ) (H : Obs V E) {k n : ℕ} {C : ℝ}
    (he : p = k+1+(n+1)) (hc : 0 ≤ C) (hd : 0 < D) (hw : ∀ z, 0 ≤ w z)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (h : Controlled G A p H (k+1) C) (a : Word G H n) (z : V → E) :
    ∑ i ∈ F, lastPay G A S p D w H a i z ≤
      6*(7*C*(1/D)^(n+1)) * (radius G A p (child G H a).I z ^ p +
        nearAvg G A D (child G H a) z ^ p) * w z := by
  let T := child G H a
  let b := radius G A p T.I z
  let y := nearAvg G A D T z
  have hb : 0 ≤ b := rad_pos G A p T.I z
  have hy : 0 ≤ y := avg_pos A _ hd _
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : ((k+1:ℕ):ℝ) ≤ p := Nat.cast_le.mpr (by omega)
  have h0 := child_control G A H hp hk hc (by positivity) phase h a z
  rw [← he] at h0
  have h1 : (∑ i ∈ F, if i = 0 then ‖read T z‖ else 0) ≤
      3*C*(1/D)^(n+1)*(b^p+y^p) := by
    refine le_trans ?_ (h0.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (pow_nonneg hy p)) (by positivity)))
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have mix : b^(k+(n+1))*y ≤ b^p + y^p := by
    have e : p = k+(n+1)+1 := by omega
    rcases le_total b y with h'|h'
    · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h' (k+(n+1))) hy).trans
      rw [← pow_succ,← e]
      exact le_add_of_nonneg_left (by positivity)
    · apply (mul_le_mul_of_nonneg_left h' (pow_nonneg hb (k+(n+1)))).trans
      rw [← pow_succ,← e]
      exact le_add_of_nonneg_right (by positivity)
  have h2 := mul_le_mul_of_nonneg_right (last_sum G A S F H he hc hd phase h a z) hy
  rw [mul_assoc (18*C*_) _ y] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left mix (by positivity))
  simp only [lastPay,← sum_mul,sum_add_distrib,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (hw z)
  have h4 := add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans (le_of_eq ?_) (h4.trans ?_)
  · unfold y T
    ring
  · have aux : 0 ≤ 3*C*(1/D)^(n+1)*(b^p+y^p) := by positivity
    apply (le_add_of_nonneg_right aux).trans
    unfold b y T
    exact le_of_eq (by ring)

#print axioms main_cont
#print axioms last_cont
#print axioms main_sum
#print axioms terminal_sum
end Kernel
