import EndpointExtraction
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)


omit [DecidableEq V] in
theorem center_list (S : LocalShell.Scales) (F : Finset ℕ) {p C : ℝ} {k : ℕ}
    (I : Finset V) (H : ℕ → Obs V E) (hp : 0 < p) (hk : (k : ℝ) ≤ p) (hc : 0 ≤ C)
    (h : ∀ z, ∑ i ∈ F, S.s i * ‖read (H i) z‖ ≤ C * radius G A p I z ^ k)
    (z : V → E) :
    ∑ i ∈ F, S.s i * ‖read (H i) z - mean G (H i)‖ ≤
      3 * C * radius G A p I z ^ k := by
  let t := p⁻¹ * (k:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : t ≤ 1 := by
    unfold t
    rw [inv_mul_le_iff₀ hp, mul_one]
    exact hk
  let Q := loadAt G A p I
  have Qc : Continuous Q := (raw_cont A hp I).add continuous_const
  have pc : Continuous (fun x : ℝ => x ^ t) :=
    continuous_id.rpow_const (fun _ => Or.inr ht)
  have rid (x : V → E) : radius G A p I x ^ k = Q x ^ t :=
    (Real.rpow_mul_natCast (load_pos G A p I x) p⁻¹ k).symm
  have hj : (∫ ω, Q (G.X ω) ^ t ∂μ) ≤ (∫ ω, Q (G.X ω) ∂μ) ^ t :=
    (Real.concaveOn_rpow ht h1).le_map_integral pc.continuousOn isClosed_Ici
      (ae_of_all _ (fun ω => load_pos G A _ _ _)) (compact_real G _ Qc)
      (compact_real G _ (pc.comp Qc))
  have hi : (∫ ω, Q (G.X ω) ∂μ) ≤ 2 * Q z := by
    unfold Q loadAt
    rw [integral_add (compact_real G _ (raw_cont A hp I)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    unfold bill
    linarith [raw_nonneg A p I z]
  have hmean : ∑ i ∈ F, S.s i * ‖mean G (H i)‖ ≤ C * (2 * Q z ^ t) := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (norm_integral_le_integral_norm _) (S.pos i).le)) ?_
    have hi' := fun i (_ : i ∈ F) => ((compact_int G _ (read_cont (H i))).norm).const_mul (S.s i)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum F hi']
    have hcomp := compact_real G _ (pc.comp Qc)
    calc
      _ ≤ ∫ ω, C * Q (G.X ω) ^ t ∂μ := by
        apply integral_mono (integrable_finsetSum F hi') (hcomp.const_mul C)
        intro ω
        simp only [Function.comp_apply]
        rw [← rid]
        exact h _
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hc
        refine hj.trans ((Real.rpow_le_rpow (integral_nonneg (fun ω =>
          load_pos G A p I (G.X ω))) hi ht).trans ?_)
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (load_pos G A p I z)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) h1)
          (Real.rpow_nonneg (load_pos G A _ _ _) _)
  have ht' := add_le_add (h z) hmean
  rw [← sum_add_distrib] at ht'
  refine le_trans (sum_le_sum fun i _ => ?_) (ht'.trans_eq (by rw [rid]; ring))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (S.pos i).le

omit [Fintype V] [CompactSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem last_coeff (p : ℕ) (s : ℝ) (H : Obs V E) {n : ℕ} (a : Word G H n) (z : V → E) :
    ‖read (lastWord G A p s H a) z‖ ≤ ‖read (child G H a) z‖ := by
  rw [last_read,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (gate_le _)

theorem child_refined {p C L : ℝ} {k j : ℕ} (H : Obs V E)
    (hp : 0 < p) (hk : (k : ℝ) ≤ p) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ L * A.a i e)
    (h : Controlled G A p H k C) (a : Word G H j) :
    ∀ z, ‖read (child G H a) z‖ ≤ 3*C*L^(j+1)*radius G A p H.I z ^ k *
      radius G A p (child G H a).I z ^ (j+1) := by
  intro z
  let R := radius G A p (support G H a) z
  have hr : 0 ≤ R := rad_pos G A p _ z
  have old := centering G A H hp hk hc h z
  let f := fun i => -G.phase (a i).val (z (a i).val)
  have he : ∀ i, ‖f i‖ ≤ L * R := by
    intro i
    rw [show f i = -G.phase (a i).val (z (a i).val) from rfl,norm_neg]
    exact (phase _ _).trans (mul_le_mul_of_nonneg_left
      (mark_le G A hp _ z (newPos G H a i).property) hl)
  have hw : ‖-((∏ i, f i) / ((j+1).factorial : ℂ))‖ ≤ (L*R)^(j+1) := by
    rw [norm_neg,norm_div,norm_prod,Complex.norm_natCast]
    refine le_trans (div_le_self (prod_nonneg fun i _ => norm_nonneg _)
      (Nat.one_le_cast.mpr (Nat.factorial_pos (j+1)))) ?_
    simpa using prod_ceiling univ (fun i => ‖f i‖) (L*R) (by positivity)
      (fun i => norm_nonneg _) he
  change ‖(read H z - mean G H) * (- ((∏ i, f i) / ((j+1).factorial : ℂ)))‖ ≤
    3 * C * L ^ (j+1) * radius G A p H.I z ^ k * R ^ (j+1)
  rw [norm_mul]
  have := rad_pos G A p H.I z
  refine (mul_le_mul old hw (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by rw [mul_pow]; ring)

theorem last_sum (S : LocalShell.Scales) (F : Finset ℕ) (H : Obs V E)
    {k n p : ℕ} {C D : ℝ} (he : p = k+1+(n+1)) (hc : 0 ≤ C) (hd : 0 < D)
    (phase : ∀ i e, ‖G.phase i e‖ ≤ (1/D) * A.a i e)
    (h : Controlled G A p H (k+1) C) (a : Word G H n) (z : V → E) :
    ∑ i ∈ F, S.s i * ‖read (lastWord G A p (S.s i) H a) z -
      mean G (lastWord G A p (S.s i) H a)‖ ≤
      18*C*(1/D)^(n+1)*radius G A p (child G H a).I z ^ (k+(n+1)) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk : ((k+1:ℕ):ℝ) ≤ p := Nat.cast_le.mpr (by omega)
  let T := child G H a
  let B := 3*C*(1/D)^(n+1)
  have hB : 0 ≤ B := by unfold B; positivity
  have aux (x : V → E) :
      ∑ i ∈ F, S.s i * ‖read (lastWord G A p (S.s i) H a) x‖ ≤
        2*B*radius G A p T.I x ^ (k+(n+1)) := by
    let b := radius G A p H.I x
    let R := radius G A p T.I x
    have hb : 0 ≤ b := rad_pos G A _ _ _
    have hr : 0 ≤ R := rad_pos G A _ _ _
    have hm : b ≤ R := rad_mono G A hp (show H.I ⊆ T.I from subset_union_left) _
    have hx : ‖read T x‖ ≤ B*b^(k+1)*R^(n+1) :=
      child_refined G A H hp hk hc (by positivity) phase h a x
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right (gate_head S F hb)
      (by positivity : 0 ≤ B*R^(k+(n+1)))) (le_of_eq (by unfold R; ring)))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [last_read,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gate_nonneg _)]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
      (gate_nonneg _)) (S.pos i).le) ?_
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hm k)
      (by have := gate_nonneg (S.s i*b); have := S.pos i; positivity :
        0 ≤ S.s i * gate (S.s i*b) * B*b*R^(n+1))
    change S.s i * (gate (S.s i*b)*(B*b^(k+1)*R^(n+1))) ≤ _
    exact le_trans (le_of_eq (by ring)) (ht.trans_eq (by rw [pow_add R k]; ring))
  refine le_trans (center_list G A S F T.I (fun i => lastWord G A p (S.s i) H a)
    hp (Nat.cast_le.mpr (by omega)) (by positivity) aux z) ?_
  unfold T B
  exact le_of_eq (by ring)

#print axioms center_list
#print axioms last_coeff
#print axioms child_refined
#print axioms last_sum
end Kernel
