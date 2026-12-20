import IntegerKernel
open Finset MeasureTheory
noncomputable section
namespace Kernel
variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def mon (l : ι → U →ₗ[ℝ] ℂ) {n : ℕ} (a : Fin n → ι) (x : U) : ℂ :=
  ∏ j, l (a j) x

def forms (l : ι → U →ₗ[ℝ] ℂ) (n : ℕ) : Submodule ℂ (U → ℂ) :=
  Submodule.span ℂ (Set.range (mon l (n := n)))

variable (l : ι → U →ₗ[ℝ] ℂ)

theorem form_scale {n : ℕ} {f : U → ℂ} (h : f ∈ forms l n) (r : ℝ) (x : U) :
    f (r • x) = (r:ℂ)^n * f x := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    simp [mon,Finset.prod_mul_distrib,Complex.real_smul]
  | zero => simp
  | add g h _ _ hg hh => simp only [Pi.add_apply,hg,hh,mul_add]
  | smul a g _ hg => simp only [Pi.smul_apply,smul_eq_mul,hg]; ring

theorem form_detect {n : ℕ} {f : U → ℂ} (h : f ∈ forms l n) (hne : f ≠ 0) :
    ∃ x : U, ‖x‖ ≤ 1 ∧ f x ≠ 0 := by
  by_contra! hh
  apply hne
  funext x
  let r : ℝ := (1+‖x‖)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hx : ‖r • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    unfold r
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have he := hh _ hx
  rw [form_scale l h] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))

structure Sampling (P : Submodule ℂ (U → ℂ)) where
  size : ℕ
  site : Fin size → U
  small : ∀ i, ‖site i‖ ≤ 1
  weight : Fin size → U → ℂ
  mem : ∀ i, weight i ∈ P

def reconstruct {P : Submodule ℂ (U → ℂ)} (T : Sampling P) (f : U → ℂ) :=
  ∑ i, f (T.site i) • T.weight i

omit [NormedSpace ℝ U] in
theorem recover_mem {P : Submodule ℂ (U → ℂ)} (T : Sampling P) (f : U → ℂ) :
    reconstruct T f ∈ P :=
  P.sum_mem fun i _ => P.smul_mem _ (T.mem i)

def extendSample {P : Submodule ℂ (U → ℂ)} (T : Sampling P) (e : U) (he : ‖e‖ ≤ 1)
    (q : U → ℂ) (hq : q ∈ P) : Sampling P where
  size := T.size+1
  site := Fin.cons e T.site
  small := by intro i; cases i using Fin.cases <;> simp [he,T.small]
  weight := Fin.cons q (fun i => T.weight i - T.weight i e • q)
  mem := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using hq
    | succ i => simpa using P.sub_mem (T.mem i) (P.smul_mem (T.weight i e) hq)

omit [NormedSpace ℝ U] in
theorem extend_eval {P : Submodule ℂ (U → ℂ)} (T : Sampling P) (e : U) (he : ‖e‖ ≤ 1)
    (q : U → ℂ) (hq : q ∈ P) (f : U → ℂ) :
    reconstruct (extendSample T e he q hq) f =
      reconstruct T f + (f e - reconstruct T f e) • q := by
  conv_lhs =>
    unfold reconstruct extendSample
    dsimp only
    rw [Fin.sum_univ_succ]
  funext x
  simp only [reconstruct,Fin.cons_zero,Fin.cons_succ,
    Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
    sub_mul,sum_mul,mul_assoc]
  ring

theorem samples_on (n : ℕ) (I : Finset (Fin n → ι)) :
    ∃ T : Sampling (forms l n), T.size ≤ I.card ∧
      ∀ a ∈ I, reconstruct T (mon l a) = mon l a := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨⟨0,Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i⟩,
      le_rfl,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨T,ht,hT⟩ := ih
    rw [card_insert_of_notMem ha]
    by_cases h : reconstruct T (mon l a) = mon l a
    · refine ⟨T,by omega,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact h
      · exact hT b hb
    let d := mon l a - reconstruct T (mon l a)
    have hd : d ∈ forms l n := (forms l n).sub_mem
      (Submodule.subset_span (Set.mem_range_self a)) (recover_mem T _)
    obtain ⟨e,he,hne⟩ := form_detect l hd (sub_ne_zero.mpr (Ne.symm h))
    let q := (d e)⁻¹ • d
    have hq : q ∈ forms l n := (forms l n).smul_mem _ hd
    refine ⟨extendSample T e he q hq,Nat.succ_le_succ ht,?_⟩
    intro b hb
    rw [extend_eval]
    rcases mem_insert.mp hb with rfl|hb
    · have eq : d e • q = d := smul_inv_smul₀ hne d
      change reconstruct T _ + d e • q = _
      rw [eq]
      unfold d
      abel
    · simp [hT b hb]

theorem interpolation [Fintype ι] (n : ℕ) :
    ∃ T : Sampling (forms l n), T.size ≤ Fintype.card ι ^ n ∧
      ∀ f ∈ forms l n, reconstruct T f = f := by
  classical
  obtain ⟨T,ht,hT⟩ := samples_on l n univ
  refine ⟨T,by simpa using ht,?_⟩
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    exact hT a (mem_univ _)
  | zero => simp [reconstruct]
  | add g h _ _ hg hh =>
    exact (show reconstruct T (g+h) = reconstruct T g + reconstruct T h by
      simp only [reconstruct,Pi.add_apply,add_smul,sum_add_distrib]).trans (by rw [hg,hh])
  | smul a g _ hg =>
    exact (show reconstruct T (a • g) = a • reconstruct T g by
      simp only [reconstruct,Pi.smul_apply,smul_sum,smul_assoc]).trans (by rw [hg])

#print axioms form_scale
#print axioms form_detect
#print axioms recover_mem
#print axioms extend_eval
#print axioms samples_on
#print axioms interpolation
end Kernel
