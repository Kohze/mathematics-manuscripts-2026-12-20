import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

open Finset Real
noncomputable section
namespace LocalShell

/-- Only geometric separation of the frequency scales is used. -/
structure Scales where
  s : ℕ → ℝ
  pos : ∀ i, 0 < s i
  sep : ∀ i j, i < j → 2 * s i ≤ s j

def dyadic : Scales where
  s i := 2 ^ i
  pos _ := by positivity
  sep i j hij := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hij

/-- Finite geometric series on an arbitrary subset, in either direction. -/
theorem geometric (F : Finset ℕ) (w : ℕ → ℝ) (c : ℝ) (hc : 1 < c)
    (hw : ∀ i, 0 ≤ w i)
    (sep : ∀ i j, i ≠ j → c * w i ≤ w j ∨ c * w j ≤ w i)
    (B : ℝ) (hb : 0 ≤ B) (bound : ∀ i ∈ F, w i ≤ B) :
    ∑ i ∈ F, w i ≤ c / (c - 1) * B := by
  have hc0 : 0 < c := by linarith
  have h1 : 0 < c - 1 := by linarith
  induction F using Finset.strongInductionOn generalizing B with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h|h
    · rw [h, sum_empty]
      positivity
    obtain ⟨k,hk,hmax⟩ := F.exists_max_image w h
    have low : ∀ i ∈ F.erase k, w i ≤ w k / c := by
      intro i hi
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      rw [le_div_iff₀ hc0, mul_comm]
      rcases sep i k hne with hx|hx
      · exact hx
      · have := mul_le_mul_of_nonneg_left (hmax i hi') hc0.le
        exact this.trans (hx.trans (hmax i hi'))
    have recur := ih (F.erase k) (erase_ssubset hk) (w k / c)
      (div_nonneg (hw k) hc0.le) low
    rw [← sum_erase_add _ _ hk]
    calc
      _ ≤ c / (c - 1) * (w k / c) + w k := add_le_add_left recur _
      _ = c / (c - 1) * w k := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound k hk) (by positivity)

variable (S : Scales)

/-- Large-mark scales, with a reciprocal weight. -/
theorem tail (F : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ i ∈ F with 1 < S.s i * a, 1 / S.s i ≤ 2 * a := by
  have sep : ∀ i j, i < j → 2 * (1 / S.s j) ≤ 1 / S.s i := by
    intro i j hij
    rw [← mul_div_assoc, div_le_div_iff₀ (S.pos j) (S.pos i)]
    simpa using S.sep i j hij
  have bound : ∀ i ∈ F.filter (fun i => 1 < S.s i * a), 1 / S.s i ≤ a := by
    intro i hi
    rw [div_le_iff₀ (S.pos i),mul_comm]
    exact (mem_filter.mp hi).2.le
  convert geometric _ (fun i => 1 / S.s i) 2 (by norm_num)
    (fun i => one_div_nonneg.mpr (S.pos i).le)
    (fun i j h => (lt_or_gt_of_ne h).elim
      (fun lt => Or.inr (sep i j lt)) (fun gt => Or.inl (sep j i gt))) a ha bound using 1
  norm_num

/-- Small-mark scales. No division by a mark, even for zero marks. -/
theorem head (F : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ i ∈ F with S.s i * a ≤ 1, S.s i * a ≤ 2 := by
  have sep : ∀ i j, i < j → 2 * (S.s i * a) ≤ S.s j * a := by
    intro i j hij
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (S.sep i j hij) ha
  have bound : ∀ i ∈ F.filter (fun i => S.s i * a ≤ 1), S.s i * a ≤ 1 :=
    fun _ hi => (mem_filter.mp hi).2
  convert geometric _ (fun i => S.s i * a) 2 (by norm_num)
    (fun i => mul_nonneg (S.pos i).le ha)
    (fun i j h => (lt_or_gt_of_ne h).elim
      (fun lt => Or.inl (sep i j lt)) (fun gt => Or.inr (sep j i gt)))
    1 zero_le_one bound using 1
  norm_num

/-- Positions are distinct, but their mark values can agree. -/
theorem prod_cap (I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (b : ℝ) (hb : 0 ≤ b) (h : ∀ i ∈ I, x i ≤ b) :
    ∏ i ∈ I, x i ≤ b ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact mul_le_mul (h i (by simp)) (ih fun j hj => h j (mem_insert_of_mem hj))
      (prod_nonneg fun j _ => hx j) hb

theorem charge (I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (k : ℕ) (hk : k ∈ I) (p : ℕ) :
    x k ^ p ≤ ∑ j ∈ I, x j ^ p :=
  single_le_sum (f := fun j => x j ^ p) (fun j _ => pow_nonneg (hx j) _) hk

/-- After division by the scale power, a term with a large factor costs
the product of p-1 marks divided by frequency. -/
theorem large (F I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hi : I.Nonempty) :
    (∑ i ∈ F with ∃ j ∈ I, 1 < S.s i * x j, (1 / S.s i) * ∏ j ∈ I, x j)
    ≤ 2 * ∑ j ∈ I, x j ^ (I.card+1) := by
  obtain ⟨k,hk,hmax⟩ := I.exists_max_image x hi
  have sub : F.filter (fun i => ∃ j ∈ I, 1 < S.s i * x j) ⊆
      F.filter (fun i => 1 < S.s i * x k) := by
    intro i hi'
    obtain ⟨hif,j,hj,hij⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨hif, hij.trans_le
      (mul_le_mul_of_nonneg_left (hmax j hj) (S.pos i).le)⟩
  rw [← sum_mul]
  have low := sum_le_sum_of_subset_of_nonneg (f := fun i => 1 / S.s i) sub
    (fun i _ _ => one_div_nonneg.mpr (S.pos i).le)
  refine le_trans (mul_le_mul (low.trans (tail S F (x k) (hx k)))
    (prod_cap I x hx (x k) (hx k) hmax) (prod_nonneg fun j _ => hx j)
    (mul_nonneg (by norm_num) (hx k))) ?_
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (charge I x hx k hk _) (by norm_num)

/-- The order-one change. One small old factor absorbs the cost of the
large neighbor. This proof incurs no logarithmic scale count. -/
theorem crossing (F I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hi : I.Nonempty) (a : ℝ) (ha : 0 ≤ a) :
    (∑ i ∈ F with (∀ j ∈ I, S.s i * x j ≤ 1) ∧ 1 < S.s i * a,
        (∏ j ∈ I, x j) * a) ≤ 2 * a ^ (I.card+1) := by
  obtain ⟨k,hk⟩ := hi
  have cmp : ∀ i ∈ F.filter (fun i => (∀ j ∈ I, S.s i * x j ≤ 1) ∧ 1 < S.s i * a),
      (∏ j ∈ I, x j) * a ≤ 1 / S.s i * a ^ I.card := by
    intro i hi'
    obtain ⟨hsmall,hbig⟩ := (mem_filter.mp hi').2
    have cap : ∀ j ∈ I.erase k, x j ≤ a := by
      intro j hj
      exact le_of_mul_le_mul_left ((hsmall j (mem_of_mem_erase hj)).trans hbig.le)
        (S.pos i)
    have hcut : x k ≤ 1 / S.s i := by
      rw [le_div_iff₀ (S.pos i),mul_comm]
      exact hsmall k hk
    have card : (I.erase k).card + 1 = I.card := by
      rw [card_erase_of_mem hk]
      have := Finset.card_pos.mpr (show I.Nonempty from ⟨k,hk⟩)
      omega
    rw [← prod_erase_mul _ _ hk]
    calc
      _ ≤ (a ^ (I.erase k).card * (1 / S.s i)) * a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (prod_cap _ x hx a ha cap) hcut (hx k) (pow_nonneg ha _)) ha
      _ = _ := by rw [← card,pow_succ]; ring
  refine le_trans (sum_le_sum cmp) ?_
  rw [← sum_mul]
  have sub : F.filter (fun i => (∀ j ∈ I, S.s i * x j ≤ 1) ∧ 1 < S.s i * a) ⊆
      F.filter (fun i => 1 < S.s i * a) :=
    fun _ hi' => mem_filter.mpr ⟨(mem_filter.mp hi').1,(mem_filter.mp hi').2.2⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := fun i => 1 / S.s i) sub
    (fun i _ _ => one_div_nonneg.mpr (S.pos i).le)
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (low.trans (tail S F a ha)) (pow_nonneg ha _)

/-- The top Taylor error and the centered correction each have p small
factors and one additional mark. The latter can be unrestricted. -/
theorem small (F I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hi : I.Nonempty) (a : ℝ) (ha : 0 ≤ a) :
    (∑ i ∈ F with ∀ j ∈ I, S.s i * x j ≤ 1,
        S.s i * (∏ j ∈ I, x j) * a) ≤
      2 * ((∑ j ∈ I, x j ^ I.card) + a ^ I.card) := by
  obtain ⟨k,hk,hmax⟩ := I.exists_max_image x hi
  have sub : F.filter (fun i => ∀ j ∈ I, S.s i * x j ≤ 1) ⊆
      F.filter (fun i => S.s i * x k ≤ 1) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2 k hk⟩
  have low := sum_le_sum_of_subset_of_nonneg (f := fun i => S.s i * x k) sub
    (fun i _ _ => mul_nonneg (S.pos i).le (hx k))
  have card : (I.erase k).card + 1 = I.card := by
    rw [card_erase_of_mem hk]
    have := Finset.card_pos.mpr (show I.Nonempty from ⟨k,hk⟩)
    omega
  have aux : ∀ b : ℝ, 0 ≤ b → x k ≤ b → a ≤ b →
      (∏ j ∈ I.erase k, x j) * a ≤ b ^ I.card := by
    intro b hb hkb hab
    rw [← card,pow_succ]
    exact mul_le_mul (prod_cap _ x hx b hb
      (fun j hj => (hmax j (mem_of_mem_erase hj)).trans hkb)) hab ha (pow_nonneg hb _)
  have suff : (∏ j ∈ I.erase k, x j) * a ≤
      (∑ j ∈ I, x j ^ I.card) + a ^ I.card := by
    rcases le_total a (x k) with h|h
    · exact (aux _ (hx k) le_rfl h).trans ((charge I x hx k hk _).trans
        (le_add_of_nonneg_right (pow_nonneg ha _)))
    · exact (aux a ha h le_rfl).trans
        (le_add_of_nonneg_left (sum_nonneg fun j _ => pow_nonneg (hx j) _))
  refine le_trans ?_ (mul_le_mul (low.trans (head S F (x k) (hx k))) suff
    (mul_nonneg (prod_nonneg fun j _ => hx j) ha) (by norm_num))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← prod_erase_mul _ _ hk]
  exact le_of_eq (by ring)

def geomCost (t : ℝ) := (2 : ℝ) ^ t / (2 ^ t - 1)

theorem power_head (F : Finset ℕ) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    ∑ i ∈ F with S.s i * a ≤ 1, (S.s i * a) ^ t ≤ geomCost t := by
  have sep : ∀ i j, i < j → (2:ℝ)^t * (S.s i * a)^t ≤ (S.s j * a)^t := by
    intro i j hij
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (S.pos i).le ha),
      ← mul_assoc]
    exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by norm_num) (S.pos i).le) ha)
      (mul_le_mul_of_nonneg_right (S.sep i j hij) ha) ht.le
  have bound : ∀ i ∈ F.filter (fun i => S.s i * a ≤ 1), (S.s i * a)^t ≤ 1 :=
    fun i hi => Real.rpow_le_one (mul_nonneg (S.pos i).le ha) (mem_filter.mp hi).2 ht.le
  simpa only [geomCost, mul_one] using geometric _ (fun i => (S.s i * a)^t)
    (2^t) (Real.one_lt_rpow (by norm_num) ht)
    (fun i => Real.rpow_nonneg (mul_nonneg (S.pos i).le ha) _)
    (fun i j h => (lt_or_gt_of_ne h).elim
      (fun lt => Or.inl (sep i j lt)) (fun gt => Or.inr (sep j i gt)))
    1 zero_le_one bound

theorem power_tail (F : Finset ℕ) (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∑ i ∈ F with ¬ S.s i * a ≤ 1, 1 / (S.s i * a) ^ t ≤ geomCost t := by
  have hp := fun i => Real.rpow_pos_of_pos (mul_pos (S.pos i) ha) t
  have sep : ∀ i j, i < j → (2:ℝ)^t * (1 / (S.s j * a)^t) ≤ 1 / (S.s i * a)^t := by
    intro i j hij
    rw [← mul_div_assoc, div_le_div_iff₀ (hp j) (hp i), mul_one, one_mul,
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (S.pos i).le ha.le),
      ← mul_assoc]
    exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by norm_num) (S.pos i).le) ha.le)
      (mul_le_mul_of_nonneg_right (S.sep i j hij) ha.le) ht.le
  have bound : ∀ i ∈ F.filter (fun i => ¬ S.s i * a ≤ 1), 1 / (S.s i * a)^t ≤ 1 := by
    intro i hi
    rw [div_le_iff₀ (hp i),one_mul]
    exact Real.one_le_rpow (le_of_not_ge (mem_filter.mp hi).2) ht.le
  simpa only [geomCost, mul_one] using geometric _ (fun i => 1 / (S.s i * a)^t)
    (2^t) (Real.one_lt_rpow (by norm_num) ht)
    (fun i => one_div_nonneg.mpr (hp i).le)
    (fun i j h => (lt_or_gt_of_ne h).elim
      (fun lt => Or.inr (sep i j lt)) (fun gt => Or.inl (sep j i gt)))
    1 zero_le_one bound

theorem scale_identity (u a : ℝ) (hu : 0 < u) (ha : 0 < a) (n : ℕ) (r : ℝ) :
    (u*a)^n / u^r = a^r * (u*a)^((n:ℝ)-r) := by
  rw [Real.rpow_sub (mul_pos hu ha), Real.rpow_natCast, Real.mul_rpow hu.le ha.le]
  have h1 := Real.rpow_pos_of_pos ha r
  have h2 := Real.rpow_pos_of_pos hu r
  field_simp

/-- The noninteger remainder, with the original minimum and an explicit
constant uniform over arbitrary finite sets of separated scales. -/
theorem fractional (F : Finset ℕ) (a r : ℝ) (ha : 0 ≤ a) (l : ℕ)
    (hl : (l:ℝ) < r) (hr : r < (l:ℝ)+1) :
    (∑ i ∈ F, min ((S.s i * a)^(l+1)) ((S.s i * a)^l) / (S.s i)^r)
      ≤ a^r * (geomCost ((l:ℝ)+1-r) + geomCost (r-l)) := by
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hl
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [Real.zero_rpow hr0.ne', zero_mul]
    apply sum_nonpos
    intro i _
    exact div_nonpos_of_nonpos_of_nonneg
      ((min_le_left _ _).trans (by simp)) (Real.rpow_nonneg (S.pos i).le _)
  rw [← sum_filter_add_sum_filter_not F (fun i => S.s i * a ≤ 1), mul_add]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (power_head S F a _ h.le (sub_pos.mpr hr)) (Real.rpow_nonneg h.le _))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg (S.pos i).le r)) ?_
    rw [scale_identity _ _ (S.pos i) h, Nat.cast_add, Nat.cast_one]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (power_tail S F a _ h (sub_pos.mpr hl)) (Real.rpow_nonneg h.le _))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg (S.pos i).le r)) ?_
    rw [scale_identity _ _ (S.pos i) h, ← neg_sub r (l:ℝ),
        Real.rpow_neg (mul_nonneg (S.pos i).le h.le),one_div]

/-- Sum over all large neighbors in the order-one replacement. -/
theorem crossing_sum (F I J : Finset ℕ) (x y : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty) :
    (∑ i ∈ F with ∀ j ∈ I, S.s i * x j ≤ 1,
      (∏ j ∈ I, x j) * ∑ k ∈ J with 1 < S.s i * y k, y k)
      ≤ 2 * ∑ k ∈ J, y k ^ (I.card+1) := by
  simp_rw [sum_filter (fun k => 1 < _ * y k) y, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [← sum_filter, filter_filter]
  exact crossing S F I x hx hi (y k) (hy k)

#print axioms geometric
#print axioms tail
#print axioms head
#print axioms prod_cap
#print axioms charge
#print axioms large
#print axioms crossing
#print axioms small
#print axioms power_head
#print axioms power_tail
#print axioms scale_identity
#print axioms fractional
#print axioms crossing_sum
end LocalShell
