import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace MarkovRates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- Average a lower bound over a ball using the common mass. -/
theorem charge (σ : Measure E) [IsFiniteMeasure σ] {d : E → ℝ}
    (hi : Integrable d σ) (hd : ∀ w, 0 ≤ d w)
    {b a h : ℝ} (hb : 0 < b) (z : E) (hm : b ≤ σ.real (ball z h))
    (ha : ∀ w, dist w z < h → a ≤ d w) :
    a ≤ (∫ w, d w ∂σ) / b := by
  have hn := integral_nonneg (μ := σ) (f := d) hd
  by_cases hp : 0 ≤ a
  · apply (le_div_iff₀ hb).2
    calc
      a * b ≤ σ.real (ball z h) * a := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hm hp
      _ = ∫ _ in ball z h, a ∂σ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in ball z h, d w ∂σ :=
        integral_mono_ae (integrable_const _) hi.integrableOn
          ((ae_restrict_mem measurableSet_ball).mono (fun w hw => ha w hw))
      _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hd)
  · exact (le_of_not_ge hp).trans (div_nonneg hn hb.le)

omit [MeasurableSpace E] [BorelSpace E] in
theorem segment_step {x y : E} {N : ℕ} (hN : 0 < (N : ℝ)) (i : ℕ) :
    dist (x + ((i : ℝ) / N) • (y - x))
      (x + (((i : ℝ) + 1) / N) • (y - x)) = dist x y / N := by
  rw [dist_add_left, dist_eq_norm, ← sub_smul,
    show (i : ℝ) / N - ((i : ℝ) + 1) / N = -(1 / N) by ring,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < (1:ℝ) / N),
    ← dist_eq_norm, dist_comm y x]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem segment_inside {x y : E} {R t : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ‖x + t • (y - x)‖ ≤ R := by
  rw [show x + t • (y - x) = (1-t) • x + t • y by
    rw [sub_smul, one_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht'), abs_of_nonneg ht]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hy ht]

/-- Route between two anchors by averaging the defect of a dual pair. -/
theorem convex_anchor_bound (σ : Measure E) [IsFiniteMeasure σ] {F G : E → ℝ}
    (hi : Integrable F σ) (hj : Integrable G σ)
    {q h b : ℝ} (hq : 0 < q) (hb : 0 < b)
    (dual : ∀ x y, F x + G y ≤ dist x y ^ q)
    {C : Set E} (seg : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ C)
    (cap : ∀ z : E, z ∈ C → b ≤ σ.real (ball z h))
    {N : ℕ} (hN : 0 < (N : ℝ)) (scale : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ (N : ℝ) * h)
    (u v' : E) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    F u + G v' ≤ (dist u x + h)^q + (dist v' y + h)^q + (N : ℝ) * (3*h)^q +
      (N + 1 : ℝ) * ((∫ w, -(F w + G w) ∂σ) / b) := by
  let D := (∫ w, -(F w + G w) ∂σ) / b
  let K := (3*h)^q
  let z := fun i : ℕ => x + ((i : ℝ) / N) • (y - x)
  have hc : ∀ w : E, 0 ≤ -(F w + G w) := by
    intro w
    have hu := dual w w
    rw [dist_self, Real.zero_rpow hq.ne'] at hu
    exact neg_nonneg.mpr hu
  have hd : ∀ u v : E, dist u v ≤ 3*h → F u + G v ≤ K :=
    fun u v huv => (dual u v).trans (Real.rpow_le_rpow dist_nonneg huv hq.le)
  have aux (i : ℕ) (hin : i ≤ N) (v : E) (hv : dist v (z i) < h) :
      F u + G v ≤ (dist u x + h)^q + i * K + i * D := by
    induction i generalizing v with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply (dual u v).trans
      apply Real.rpow_le_rpow dist_nonneg _ hq.le
      simp [z, dist_comm v x] at hv
      linarith [dist_triangle u x v]
    | succ i ih =>
      have hiN := Nat.le_of_succ_le hin
      have hbz : z i ∈ C := seg x hx y hy (i / (N : ℝ)) (by positivity)
        ((div_le_iff₀ hN).2 (by rw [one_mul]; exact_mod_cast hiN))
      have hs : dist (z i) (z (i+1)) ≤ h := by
        unfold z
        rw [Nat.cast_add, Nat.cast_one, segment_step hN]
        exact (div_le_iff₀ hN).2 (by rw [mul_comm]; exact scale x hx y hy)
      have hu : F u + G v - ((dist u x + h)^q + i * K + i * D) - K ≤ D := by
        apply charge σ (hi.add hj).neg hc hb (z i) (cap _ hbz)
        intro w hw
        have hdist : dist w v ≤ 3*h := by
          linarith [dist_triangle4 w (z i) (z (i+1)) v, dist_comm v (z (i+1))]
        change _ ≤ -(F w + G w)
        linarith [ih hiN w hw, hd w v hdist]
      rw [Nat.cast_succ]
      linarith
  have hu : F u + G v' - ((dist u x + h)^q + N * K + N * D) - (dist v' y + h)^q ≤ D := by
    apply charge σ (hi.add hj).neg hc hb y (cap _ hy)
    intro w hw
    have H := aux N le_rfl w (by simpa [z, div_self hN.ne'] using hw)
    have H' : F w + G v' ≤ (dist v' y + h)^q := (dual w v').trans
      (Real.rpow_le_rpow dist_nonneg (by linarith [dist_triangle w y v', dist_comm y v']) hq.le)
    change _ ≤ -(F w + G w)
    linarith
  change _ ≤ _ + _ + N * K + (N + 1 : ℝ) * D
  linarith

/-- Route between two anchors by averaging the defect of a dual pair. -/
theorem anchor_bound (σ : Measure E) [IsFiniteMeasure σ] {F G : E → ℝ}
    (hi : Integrable F σ) (hj : Integrable G σ)
    {q h R b : ℝ} (hq : 0 < q) (hb : 0 < b)
    (dual : ∀ x y, F x + G y ≤ dist x y ^ q)
    (cap : ∀ z : E, ‖z‖ ≤ R → b ≤ σ.real (ball z h))
    {N : ℕ} (hN : 0 < (N : ℝ)) (scale : 2 * R ≤ (N : ℝ) * h)
    (u v' : E) {x y : E} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    F u + G v' ≤ (dist u x + h)^q + (dist v' y + h)^q + (N : ℝ) * (3*h)^q +
      (N + 1 : ℝ) * ((∫ w, -(F w + G w) ∂σ) / b) := by
  exact convex_anchor_bound σ hi hj hq hb dual (C := {w : E | ‖w‖ ≤ R})
    (fun _ hw _ hv _ ht ht' => segment_inside hw hv ht ht') cap hN
    (fun w hw v hv => (dist_le_norm_add_norm w v).trans
      ((add_le_add (show ‖w‖ ≤ R from hw) (show ‖v‖ ≤ R from hv)).trans
        (by linarith))) u v' hx hy

omit [MeasurableSpace E] [BorelSpace E] in
theorem anchor (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ z : E, ‖z‖ ≤ R ∧ dist x z = max (‖x‖ - R) 0 := by
  by_cases hx : ‖x‖ ≤ R
  · exact ⟨x, hx, by rw [dist_self, max_eq_right (by linarith)]⟩
  have hn : 0 < ‖x‖ := by linarith
  refine ⟨(R / ‖x‖) • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R / ‖x‖),
      div_mul_cancel₀ _ hn.ne']
  · rw [dist_eq_norm, show x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        ((div_le_iff₀ hn).2 (by linarith))), max_eq_left (by linarith), sub_mul,
      div_mul_cancel₀ _ hn.ne', one_mul]

def sharpFactor (p q : ℝ) : ℝ := (q / p)^q * ((p-q)/p)^(p-q)

/-- The factor in the exterior transport cost, by weighted AM-GM. -/
theorem exterior {p q t s : ℝ} (hq : 0 < q) (hp : q < p)
    (hs : 0 < s) (ht : s ≤ t) :
    (t-s)^q ≤ (sharpFactor p q / s^(p-q)) * t^p := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < q / p := by positivity
  have h2 : 0 < (p-q)/p := div_pos (by linarith) hp0
  have hc : 0 ≤ t-s := by linarith
  have hw := Real.geom_mean_le_arith_mean2_weighted h1.le h2.le
    (div_nonneg hc h1.le) (div_nonneg hs.le h2.le)
    (by field_simp; ring)
  rw [mul_div_cancel₀ _ h1.ne', mul_div_cancel₀ _ h2.ne', sub_add_cancel] at hw
  have hpow := Real.rpow_le_rpow (by positivity) hw hp0.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne',
    Real.div_rpow hc h1.le, Real.div_rpow hs.le h2.le] at hpow
  unfold sharpFactor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have he := (div_le_iff₀ (by positivity : 0 < (q/p)^q * ((p-q)/p)^(p-q))).mp
    (by rw [← div_mul_div_comm]; exact hpow :
      (t-s)^q * s^(p-q) / ((q/p)^q * ((p-q)/p)^(p-q)) ≤ t^p)
  linarith

theorem endpoint {p q h R t : ℝ} (hq : 0 < q) (hp : q < p)
    (hh : 0 < h) (hr : h < R) (ht : 0 ≤ t) :
    (max (t-R) 0 + h)^q ≤ h^q + sharpFactor p q / (R-h)^(p-q) * t^p := by
  by_cases hx : t ≤ R
  · rw [max_eq_right (by linarith : t-R ≤ 0), zero_add]
    have hp0 : 0 < p := by linarith
    have h1 : 0 < p-q := by linarith
    have h2 : 0 < R-h := by linarith
    unfold sharpFactor
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_left (by linarith : 0 ≤ t-R), show t-R+h = t-(R-h) by ring]
    exact (exterior hq hp (sub_pos.mpr hr) (by linarith)).trans
      (le_add_of_nonneg_left (by positivity))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem pair_average {α β : Measure E} [IsFiniteMeasure α] [IsFiniteMeasure β]
    {F G : E → ℝ} (hi : Integrable F α) (hj : Integrable G β)
    {m C : ℝ} (hm : 0 < m) (ha : α.real univ = m) (hb : β.real univ = m)
    (h : ∀ x y, F x + G y ≤ C) :
    (∫ x, F x ∂α) + (∫ y, G y ∂β) ≤ m * C := by
  have aux (x : E) : F x ≤ C - (∫ y, G y ∂β) / m := by
    have hu := integral_mono hj (integrable_const (C-F x))
      (show G ≤ fun _ => C-F x from fun y => by dsimp; linarith [h x y])
    rw [integral_const, smul_eq_mul, hb] at hu
    exact le_sub_comm.mp ((div_le_iff₀ hm).mpr (by linarith))
  have hv := integral_mono hi (integrable_const (C - (∫ y, G y ∂β) / m)) aux
  rw [integral_const, smul_eq_mul, ha, mul_sub, mul_div_cancel₀ _ hm.ne'] at hv
  linarith
/-- Finite-scale bound for every integrable admissible pair. The two measures
are decomposed as common mass plus positive residuals of the same mass.
No optimal plan, density of the common part or measurability of chosen paths
is assumed. -/
theorem dual_projection
    (σ α β : Measure E) [IsFiniteMeasure σ] [IsFiniteMeasure α] [IsFiniteMeasure β]
    {F G : E → ℝ} (fi : Integrable F σ) (gi : Integrable G σ)
    (fa : Integrable F α) (gb : Integrable G β)
    {q h m : ℝ} (hq : 0 < q)
    {C : Set E} (seg : ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → x + t • (y - x) ∈ C)
    (Jc : E → ℝ) (proj : ∀ u, ∃ z ∈ C, (dist u z + h)^q ≤ Jc u)
    (hm : 0 < m) (ha : α.real univ = m) (hb : β.real univ = m)
    (pa : Integrable Jc α) (pb : Integrable Jc β)
    (dual : ∀ x y, F x + G y ≤ dist x y ^ q)
    {N : ℕ} (hN : 0 < (N : ℝ)) (scale : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ (N : ℝ) * h)
    (cap : ∀ z : E, z ∈ C → (N + 2 : ℝ) * m ≤ (σ + β).real (ball z h)) :
    (∫ x, F x ∂(σ+α)) + (∫ y, G y ∂(σ+β)) ≤
      m * (N * (3*h)^q) + ((∫ x, Jc x ∂α) + (∫ y, Jc y ∂β)) := by
  let T := N * (3*h)^q
  let B := (N + 1 : ℝ) * m
  have Bpos : 0 < B := by unfold B; positivity
  have common (z : E) (hz : z ∈ C) : B ≤ σ.real (ball z h) := by
    have hu := cap z hz
    rw [measureReal_add_apply] at hu
    have hv := measureReal_mono (μ := β) (subset_univ (ball z h))
    rw [hb] at hv
    unfold B
    linarith
  let J := ∫ w, -(F w + G w) ∂σ
  have pt (u v : E) :
      (F u - Jc u) + (G v - Jc v) ≤ T + (N + 1 : ℝ) * (J / B) := by
    obtain ⟨x,hx,ex⟩ := proj u
    obtain ⟨y,hy,ey⟩ := proj v
    have hc := convex_anchor_bound σ fi gi hq Bpos dual seg common hN scale u v hx hy
    unfold T J
    linarith
  have hu := pair_average (fa.sub pa) (gb.sub pb) hm ha hb pt
  simp only [Pi.sub_apply] at hu
  rw [integral_sub fa pa, integral_sub gb pb,
    mul_add,
    show m * ((N + 1 : ℝ) * (J / B)) = J by
      rw [← mul_assoc, mul_comm m]; exact mul_div_cancel₀ _ Bpos.ne'] at hu
  have jeq : J = -((∫ x, F x ∂σ) + ∫ y, G y ∂σ) := by
    unfold J
    rw [integral_neg, integral_add fi gi]
  rw [integral_add_measure fi fa, integral_add_measure gi gb]
  change _ ≤ m * T + _
  linarith

/-- Finite-scale bound for every integrable admissible pair. The two measures
are decomposed as common mass plus positive residuals of the same mass.
No optimal plan, density of the common part or measurability of chosen paths
is assumed. -/
theorem dual_transport
    (σ α β : Measure E) [IsFiniteMeasure σ] [IsFiniteMeasure α] [IsFiniteMeasure β]
    {F G : E → ℝ} (fi : Integrable F σ) (gi : Integrable G σ)
    (fa : Integrable F α) (gb : Integrable G β)
    {p q h R m : ℝ} (hq : 0 < q) (hp : q < p) (hh : 0 < h) (hr : h < R)
    (hm : 0 < m) (ha : α.real univ = m) (hb : β.real univ = m)
    (pa : Integrable (fun x => ‖x‖^p) α) (pb : Integrable (fun x => ‖x‖^p) β)
    (dual : ∀ x y, F x + G y ≤ dist x y ^ q)
    {N : ℕ} (hN : 0 < (N : ℝ)) (scale : 2 * R ≤ (N : ℝ) * h)
    (cap : ∀ z : E, ‖z‖ ≤ R → (N + 2 : ℝ) * m ≤ (σ + β).real (ball z h)) :
    (∫ x, F x ∂(σ+α)) + (∫ y, G y ∂(σ+β)) ≤
      m * (2 * h^q + N * (3*h)^q) +
      sharpFactor p q / (R-h)^(p-q) * ((∫ x, ‖x‖^p ∂α) + (∫ y, ‖y‖^p ∂β)) := by
  let L := sharpFactor p q / (R-h)^(p-q)
  let T := 2 * h^q + N * (3*h)^q
  let B := (N + 1 : ℝ) * m
  have Bpos : 0 < B := by unfold B; positivity
  have common (z : E) (hz : ‖z‖ ≤ R) : B ≤ σ.real (ball z h) := by
    have hu := cap z hz
    rw [measureReal_add_apply] at hu
    have hv := measureReal_mono (μ := β) (subset_univ (ball z h))
    rw [hb] at hv
    unfold B
    linarith
  let J := ∫ w, -(F w + G w) ∂σ
  have pt (u v : E) :
      (F u - L * ‖u‖^p) + (G v - L * ‖v‖^p) ≤ T + (N + 1 : ℝ) * (J / B) := by
    obtain ⟨x,hx,ex⟩ := anchor u (hh.trans hr)
    obtain ⟨y,hy,ey⟩ := anchor v (hh.trans hr)
    have hc := anchor_bound σ fi gi hq Bpos dual common hN scale u v hx hy
    rw [ex,ey] at hc
    unfold L T J
    linarith [endpoint hq hp hh hr (norm_nonneg u), endpoint hq hp hh hr (norm_nonneg v)]
  have hu := pair_average (fa.sub (pa.const_mul L)) (gb.sub (pb.const_mul L)) hm ha hb pt
  simp only [Pi.sub_apply] at hu
  rw [integral_sub fa (pa.const_mul L), integral_sub gb (pb.const_mul L),
    integral_const_mul, integral_const_mul, mul_add,
    show m * ((N + 1 : ℝ) * (J / B)) = J by
      rw [← mul_assoc, mul_comm m]; exact mul_div_cancel₀ _ Bpos.ne'] at hu
  have jeq : J = -((∫ x, F x ∂σ) + ∫ y, G y ∂σ) := by
    unfold J
    rw [integral_neg, integral_add fi gi]
  rw [integral_add_measure fi fa, integral_add_measure gi gb]
  change _ ≤ m * T + L * _
  linarith

/-- The optimizing radius attains the AM-GM constant exactly. -/
theorem sharp_radius {p q s : ℝ} (hq : 0 < q) (hp : q < p) (hs : 0 < s) :
    ∃ t : ℝ, s < t ∧ t = p / (p-q) * s ∧
      (t-s)^q = sharpFactor p q / s^(p-q) * t^p := by
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p-q := by linarith
  let t := p / (p-q) * s
  have ht : 0 < t := by unfold t; positivity
  have he : t-s = q/p * t := by unfold t; field_simp; ring
  have hf : s = (p-q)/p * t := by unfold t; field_simp
  have hl : 0 < q / p * t := by positivity
  refine ⟨t, by linarith, rfl, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), he]
  conv_lhs => rhs; rw [hf]
  rw [Real.mul_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) ht.le]
  have hx : t^q * t^(p-q) = t^p := by
    rw [← Real.rpow_add ht, show q+(p-q)=p by ring]
  unfold sharpFactor
  rw [← hx]
  ring

omit [NormedSpace ℝ E] in
/-- A separated atom gives an explicit admissible dual pair on the other side. -/
theorem atom_lower (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : E) {S : Set E} (hS : MeasurableSet S) {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r)
    (sep : ∀ y, y ∉ S → r ≤ dist x y) :
    ∃ F G : E → ℝ, Integrable F μ ∧ Integrable G ν ∧
      (∀ a b, F a + G b ≤ dist a b ^ q) ∧
      (∫ a, F a ∂μ) + (∫ b, G b ∂ν) = (μ.real {x} - ν.real S) * r^q := by
  classical
  let F := ({x} : Set E).indicator (fun _ => r^q)
  let G := S.indicator (fun _ => -(r^q))
  refine ⟨F, G, (integrable_const _).indicator (measurableSet_singleton x),
    (integrable_const _).indicator hS, ?_, ?_⟩
  · intro a b
    have hn := Real.rpow_nonneg hr q
    have hd := Real.rpow_nonneg (dist_nonneg (x := a) (y := b)) q
    unfold F G
    by_cases ha : a = x
    · subst a
      rw [indicator_of_mem (mem_singleton x)]
      by_cases hb : b ∈ S
      · rw [indicator_of_mem hb]; linarith
      · rw [indicator_of_notMem hb, add_zero]
        exact Real.rpow_le_rpow hr (sep b hb) hq.le
    · rw [indicator_of_notMem (show a ∉ ({x} : Set E) from ha)]
      by_cases hb : b ∈ S
      · rw [indicator_of_mem hb]; linarith
      · rw [indicator_of_notMem hb]; linarith
  · unfold F G
    rw [integral_indicator (measurableSet_singleton x), integral_indicator hS,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring
end MarkovRates

#print axioms MarkovRates.charge
#print axioms MarkovRates.segment_step
#print axioms MarkovRates.segment_inside
#print axioms MarkovRates.convex_anchor_bound
#print axioms MarkovRates.anchor_bound
#print axioms MarkovRates.anchor
#print axioms MarkovRates.exterior
#print axioms MarkovRates.endpoint
#print axioms MarkovRates.pair_average
#print axioms MarkovRates.dual_projection
#print axioms MarkovRates.dual_transport
#print axioms MarkovRates.sharp_radius
#print axioms MarkovRates.atom_lower
