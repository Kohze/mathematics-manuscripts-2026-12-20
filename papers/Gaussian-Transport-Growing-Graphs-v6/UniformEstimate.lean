import FourierRemainder
open MeasureTheory Filter Set Topology
open scoped SchwartzMap FourierTransform ENNReal RealInnerProductSpace
noncomputable section
namespace Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A single deterministic sequence dominates all admissible profiles and
shifts, even if a different triple is selected at every frequency. -/
def boundAt (n : ℕ) (r C A s : ℝ) :=
  2 * C * (min ((s*A)^(n+1)) ((s*A)^n) / s^r)

theorem uniform_bound (ψ : 𝓢(E,ℂ)) (Y W : E) (M n : ℕ)
    (r C A B s : ℝ) (hs : 1 ≤ s) (hw : ‖W‖ ≤ A) (ha : A ≤ B)
    (hc : cost volume (𝓕⁻ ψ) Y M n B ≤ C) :
    (∫ z, ‖poly Y M s z • 𝓕⁻ (remFun ψ (s • W) n) z‖) / s^r ≤
      boundAt n r C A s := by
  have ha0 := (norm_nonneg _).trans hw
  have hb := ha0.trans ha
  have h0 := cost_nonneg volume (𝓕⁻ ψ) Y M n B hb
  have hs0 : 0 ≤ s := by linarith
  rw [← residual_norm ψ Y W M n s hs,boundAt,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hs0 _)
  have ht := mul_nonneg hs0 ha0
  exact (ShellTaylor.both _ n _ _ h0 ht
    (normalized volume _ _ _ _ _ A B s hw ha hs)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
        (le_min (pow_nonneg ht _) (pow_nonneg ht _)))

theorem uniform_sum (S : LocalShell.Scales)
    (I J : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hi : I.Nonempty)
    (D K p r C : ℝ) (hd : 0 < D) (hk : 0 ≤ K) (hp : 1 ≤ p) (hc : 0 ≤ C)
    (he : p = I.card + r) (size : (J.card:ℝ) ≤ K * D)
    (n : ℕ) (hl : (n:ℝ) < r) (hr : r < (n:ℝ)+1) :
    let u := fun i => (∏ j ∈ I, x j) * boundAt n r C ((∑ j ∈ J, y j) / D) (S.s i)
    Summable u ∧ ∑' i, u i ≤
      2 * C * (LocalShell.geomCost ((n:ℝ)+1-r) + LocalShell.geomCost (r-n)) *
        ((∑ j ∈ I, x j ^ p) + K ^ (p-1) * (∑ j ∈ J, y j ^ p) / D) := by
  have prod0 : 0 ≤ ∏ j ∈ I, x j := Finset.prod_nonneg fun j _ => hx j
  have hcost : ∀ t : ℝ, 0 < t → 0 ≤ LocalShell.geomCost t := by
    intro t ht
    unfold LocalShell.geomCost
    exact div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) ht.le))
  have hg := add_nonneg (hcost _ (sub_pos.mpr hr)) (hcost _ (sub_pos.mpr hl))
  have ha := div_nonneg (Finset.sum_nonneg (s := J) (fun j _ => hy j)) hd.le
  apply ShellMoment.infinite
  · intro i
    have ht := mul_nonneg (S.pos i).le ha
    exact mul_nonneg prod0 (mul_nonneg (by positivity)
      (div_nonneg (le_min (pow_nonneg ht _) (pow_nonneg ht _)) (Real.rpow_nonneg (S.pos i).le _)))
  intro F
  unfold boundAt
  rw [← Finset.mul_sum,← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (LocalShell.fractional S F _ r ha n hl hr) (by positivity : 0 ≤ 2 * C)) prod0) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ShellMoment.mixed I J x y hx hy hi D K p r hd hk hp (le_trans (by positivity) hl.le) he size)
    (mul_nonneg (by positivity : 0 ≤ 2 * C) hg))
  exact le_of_eq (by ring)

#print axioms uniform_bound
#print axioms uniform_sum
end Kernel
