import Sampling
open Finset MeasureTheory
noncomputable section
namespace Kernel
variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (l : ι → U →ₗ[ℝ] ℂ)

theorem constant_form (c : ℂ) : (fun _ : U => c) ∈ forms l 0 := by
  have hh : mon l (Fin.elim0 : Fin 0 → ι) ∈ forms l 0 :=
    Submodule.subset_span (Set.mem_range_self _)
  convert (forms l 0).smul_mem c hh using 1
  ext x
  simp [mon]

theorem linear_form (i : ι) : (fun u => l i u) ∈ forms l 1 := by
  have h : mon l (fun _ : Fin 1 => i) ∈ forms l 1 :=
    Submodule.subset_span (Set.mem_range_self _)
  convert h using 1
  funext x
  simp [mon]

theorem adjoin_form {n : ℕ} {f : U → ℂ} (hf : f ∈ forms l n) (i : ι) :
    (fun u => f u * l i u) ∈ forms l (n+1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    have hh : mon l (Fin.cons i a) ∈ forms l (n+1) :=
      Submodule.subset_span (Set.mem_range_self _)
    convert hh using 1
    funext x
    simp [mon,Fin.prod_univ_succ,mul_comm]
  | zero => convert (forms l (n+1)).zero_mem using 1; funext u; simp
  | add g h _ _ hg hh =>
    convert (forms l (n+1)).add_mem hg hh using 1
    funext x
    simp [add_mul]
  | smul a g _ hg =>
    convert (forms l (n+1)).smul_mem a hg using 1
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem form_times_linear {n : ℕ} {f g : U → ℂ} (hf : f ∈ forms l n) (hg : g ∈ forms l 1) :
    (fun u => f u * g u) ∈ forms l (n+1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a,rfl⟩ := hg
    simpa [mon] using adjoin_form l hf (a 0)
  | zero => convert (forms l (n+1)).zero_mem using 1; funext u; simp
  | add g h _ _ hg hh =>
    convert (forms l (n+1)).add_mem hg hh using 1
    funext x
    simp [mul_add]
  | smul a g _ hg =>
    convert (forms l (n+1)).smul_mem a hg using 1
    funext x
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem append_product {n j : ℕ} {f : U → ℂ} (hf : f ∈ forms l n)
    (g : Fin j → U → ℂ) (hg : ∀ i, g i ∈ forms l 1) :
    (fun u => f u * ∏ i, g i u) ∈ forms l (n+j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have hh := form_times_linear l (ih (fun i => g i.succ) (fun i => hg _)) (hg 0)
    convert hh using 1
    funext x
    rw [Fin.prod_univ_succ]
    ring

theorem integral_form [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (f : U → Ω → ℂ) (hf : ∀ ω, (fun u => f u ω) ∈ forms l n)
    (hi : ∀ u, Integrable (f u) μ) :
    (fun u => ∫ ω, f u ω ∂μ) ∈ forms l n := by
  obtain ⟨T,_,ht⟩ := interpolation l n
  let g := fun u => ∫ ω, f u ω ∂μ
  have eq : reconstruct T g = g := by
    funext u
    simp only [reconstruct,g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun i _ => (hi (T.site i)).mul_const (T.weight i u))]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    have he := congrFun (ht _ (hf ω)) u
    simpa only [reconstruct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he
  change g ∈ forms l n
  rw [← eq]
  exact recover_mem T g

theorem evaluated_form [Fintype ι] (n : ℕ) :
    ∃ T : Sampling (forms l n), T.size ≤ Fintype.card ι ^ n ∧
      ∀ f ∈ forms l n, ∀ (r : ℝ) (x : U),
        f (r • x) = (r:ℂ)^n * ∑ i, f (T.site i) * T.weight i x := by
  obtain ⟨T,ht,hT⟩ := interpolation l n
  refine ⟨T,ht,?_⟩
  intro f hf r x
  rw [form_scale l hf]
  have h := congrFun (hT f hf) x
  simp only [reconstruct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  rw [h]

#print axioms constant_form
#print axioms linear_form
#print axioms adjoin_form
#print axioms form_times_linear
#print axioms append_product
#print axioms integral_form
#print axioms evaluated_form
end Kernel
