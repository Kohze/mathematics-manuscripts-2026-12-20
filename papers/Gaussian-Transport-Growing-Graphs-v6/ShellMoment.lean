import ShellTaylor
import Mathlib.Analysis.MeanInequalities
open Finset
noncomputable section
namespace ShellMoment

theorem average (J : Finset ℕ) (y : ℕ → ℝ) (hy : ∀ j, 0 ≤ y j)
    (D K p : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p)
    (size : (J.card:ℝ) ≤ K * D) :
    ((∑ j ∈ J, y j) / D) ^ p ≤ K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D := by
  have hn := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J (f := y) hp (fun j _ => hy j)
  have hc := Real.rpow_le_rpow (by positivity) size (sub_nonneg.mpr hp)
  have hs : 0 ≤ ∑ j ∈ J, y j ^ p := sum_nonneg fun j _ => Real.rpow_nonneg (hy j) _
  rw [Real.div_rpow (sum_nonneg fun j _ => hy j) hd.le]
  have hD := Real.rpow_pos_of_pos hd p
  refine le_trans (div_le_div_of_nonneg_right
    (hn.trans (mul_le_mul_of_nonneg_right hc hs)) hD.le) ?_
  rw [Real.mul_rpow hk hd.le,Real.rpow_sub_one hd.ne']
  exact le_of_eq (by field_simp)

theorem product (I : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hi : I.Nonempty) (A r p : ℝ) (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hp : p = I.card + r) :
    (∏ j ∈ I, x j) * A ^ r ≤ (∑ j ∈ I, x j ^ p) + A ^ p := by
  obtain ⟨k,hk,hmax⟩ := I.exists_max_image x hi
  have cap : ∀ b : ℝ, 0 ≤ b → x k ≤ b → A ≤ b →
      (∏ j ∈ I, x j) * A ^ r ≤ b ^ p := by
    intro b hb hkb hab
    rw [hp,Real.rpow_add_of_nonneg hb (by positivity) hr,Real.rpow_natCast]
    exact mul_le_mul (LocalShell.prod_cap I x hx b hb (fun j hj => (hmax j hj).trans hkb))
      (Real.rpow_le_rpow ha hab hr) (Real.rpow_nonneg ha _) (pow_nonneg hb _)
  have hs : ∀ j ∈ I, 0 ≤ x j ^ p := fun j _ => Real.rpow_nonneg (hx j) _
  rcases le_total A (x k) with h|h
  · exact (cap _ (hx k) le_rfl h).trans ((single_le_sum hs hk).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg ha _)))
  · exact (cap _ ha h le_rfl).trans (le_add_of_nonneg_left (sum_nonneg hs))

theorem mixed (I J : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty)
    (D K p r : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p)
    (hr : 0 ≤ r) (he : p = I.card + r) (size : (J.card:ℝ) ≤ K * D) :
    (∏ j ∈ I, x j) * ((∑ j ∈ J, y j) / D) ^ r ≤
      (∑ j ∈ I, x j ^ p) + K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D :=
  (product I x hx hi _ r p (div_nonneg (sum_nonneg fun j _ => hy j) hd.le) hr he).trans
    (add_le_add_right (average J y hy D K p hd hk hp size) _)

theorem infinite {u : ℕ → ℝ} {C : ℝ} (hu : ∀ i, 0 ≤ u i)
    (hs : ∀ F : Finset ℕ, ∑ i ∈ F, u i ≤ C) :
    Summable u ∧ ∑' i, u i ≤ C :=
  ⟨summable_of_sum_le hu hs, Real.tsum_le_of_sum_le hu hs⟩

/-- The noninteger deterministic contribution over infinitely many scales.
The hypothesis Regular records the derivative bounds on the translated kernel. -/
theorem fractional_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : LocalShell.Scales) (f : ℕ → ℝ → E)
    (I J : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty)
    (D K p r C : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p) (hc : 0 ≤ C)
    (he : p = I.card + r) (size : (J.card:ℝ) ≤ K * D)
    (n : ℕ) (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1)
    (h : ∀ i, ShellTaylor.Regular (f i) n C (S.s i * ((∑ j ∈ J, y j) / D))) :
    let u := fun i => (∏ j ∈ I, x j) * (‖ShellTaylor.residual (f i) n‖ / S.s i ^ r)
    Summable u ∧ ∑' i, u i ≤
      2 * C * (LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n)) *
        ((∑ j ∈ I, x j ^ p) + K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D) := by
  have prod0 : 0 ≤ ∏ j ∈ I, x j := prod_nonneg fun j _ => hx j
  have hcost : ∀ t : ℝ, 0 < t → 0 ≤ LocalShell.geomCost t := by
    intro t ht
    unfold LocalShell.geomCost
    exact div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ht.le))
  have hg := add_nonneg (hcost _ (sub_pos.mpr hr)) (hcost _ (sub_pos.mpr hl))
  apply infinite
  · intro i
    exact mul_nonneg prod0 (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (S.pos i).le _))
  intro F
  rw [← mul_sum]
  have ha := div_nonneg (sum_nonneg (s := J) (fun j _ => hy j)) hd.le
  refine le_trans (mul_le_mul_of_nonneg_left
    (ShellTaylor.fractional S F f n r C _ hl hr hc ha (fun i _ => h i)) prod0) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mixed I J x y hx hy hi D K p r hd hk hp (le_trans (by positivity) hl.le) he size)
    (mul_nonneg (by positivity : 0 ≤ 2 * C) hg))
  exact le_of_eq (by ring)

#print axioms average
#print axioms product
#print axioms mixed
#print axioms infinite
#print axioms fractional_series
end ShellMoment
