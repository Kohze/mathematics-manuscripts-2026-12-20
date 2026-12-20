import FormAlgebra
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Kernel
variable {Ω V E : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
  [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (G : Graph μ V E) (A : Marks V E)

variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (l : ι → U →ₗ[ℝ] ℂ)
structure Pencil (U V E : Type*) [TopologicalSpace E] where
  z : U → V → E → ℂ
  cont : ∀ u i, Continuous (z u i)

structure Family (U V E : Type*) [TopologicalSpace E] where
  I : Finset V
  f : U → (↥I → E) → ℂ
  cont : ∀ u, Continuous (f u)

variable (Z : Pencil U V E) (H : Family U V E)

def freq (u : U) : Graph μ V E := { G with phase := Z.z u, cont := Z.cont u }
def Family.atU (H : Family U V E) (u : U) : Obs V E := ⟨H.I,H.f u,H.cont u⟩
def Family.degree (H : Family U V E) (l : ι → U →ₗ[ℝ] ℂ) (k : ℕ) :=
  ∀ z, (fun u => read (H.atU u) z) ∈ forms l k

abbrev Letters (j : ℕ) := Fin (j+1) → ↥(H.I.biUnion G.N)
def pushWord {j : ℕ} (a : Letters G H j) : Family U V E where
  I := H.I ∪ univ.image (fun i => (a i).val)
  f u := (child (freq G Z u) (H.atU u) a).f
  cont u := (child (freq G Z u) (H.atU u) a).cont

def pushLast (p : ℕ) (s : ℝ) {j : ℕ} (a : Letters G H j) : Family U V E where
  I := H.I ∪ univ.image (fun i => (a i).val)
  f u := (lastWord (freq G Z u) A p s (H.atU u) a).f
  cont u := (lastWord (freq G Z u) A p s (H.atU u) a).cont

variable [Fintype ι]

omit [DecidableEq V] in
theorem mean_form {k : ℕ} (h : H.degree l k) :
    (fun u => mean G (H.atU u)) ∈ forms l k :=
  integral_form l (fun u ω => read (H.atU u) (G.X ω))
    (fun ω => h (G.X ω)) (fun u => compact_int G _ (read_cont (H.atU u)))

omit [DecidableEq V] in
theorem centered_form {k : ℕ} (h : H.degree l k) (z : V → E) :
    (fun u => read (H.atU u) z - mean G (H.atU u)) ∈ forms l k :=
  (forms l k).sub_mem (h z) (mean_form G l H h)

theorem word_form {j k : ℕ} (hz : ∀ i e, (fun u => Z.z u i e) ∈ forms l 1)
    (h : H.degree l k) (a : Letters G H j) :
    (pushWord G Z H a).degree l (k+(j+1)) := by
  intro z
  have hh := append_product l (centered_form G l H h z)
    (fun i u => -Z.z u (a i).val (z (a i).val))
    (fun i => (forms l 1).neg_mem (hz _ _))
  convert (forms l (k+(j+1))).smul_mem (-(((j+1).factorial : ℂ)⁻¹)) hh using 1
  funext u
  change (read (H.atU u) z - mean G (H.atU u)) *
    (-((∏ i, -Z.z u (a i).val (z (a i).val)) / ((j+1).factorial : ℂ))) = _
  simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem last_form {j k : ℕ} (hz : ∀ i e, (fun u => Z.z u i e) ∈ forms l 1)
    (h : H.degree l k) (p : ℕ) (s : ℝ) (a : Letters G H j) :
    (pushLast G A Z H p s a).degree l (k+(j+1)) := by
  intro z
  convert (forms l (k+(j+1))).smul_mem (gate (s*radius G A p H.I z) : ℂ)
    (word_form G l Z H hz h a z) using 1
  funext u
  exact last_read (freq G Z u) A p s (H.atU u) a z

theorem extra_form {k : ℕ} (hz : ∀ i e, (fun u => Z.z u i e) ∈ forms l 1)
    (h : H.degree l k) (p : ℕ) (s : ℝ) (n : ℕ) :
    (fun u => extra (freq G Z u) A p s n (H.atU u)) ∈ forms l (k+(n+1)) := by
  have hm := (forms l (k+(n+1))).sum_mem (t := (univ : Finset (Letters G H n)))
    (fun a _ => mean_form G l _ (last_form G A l Z H hz h p s a))
  convert hm using 1
  funext u
  rw [Finset.sum_apply]
  rfl

def truncSpace (l : ι → U →ₗ[ℝ] ℂ) (n : ℕ) :=
  ⨆ j : Fin (n+1), forms l j.val

theorem top_form (hz : ∀ i e, (fun u => Z.z u i e) ∈ forms l 1)
    (p : ℕ) (s : ℝ) (n : ℕ) {k : ℕ} (h : H.degree l k) :
    (fun u => accumulate (freq G Z u) (extra (freq G Z u) A p s) n (H.atU u)) ∈
      forms l (k+(n+1)) := by
  induction n using Nat.strong_induction_on generalizing H k with
  | h n ih =>
    let f := fun (j : Fin n) (a : Letters G H j.val) (u : U) =>
      accumulate (freq G Z u) (extra (freq G Z u) A p s) (n-(j.val+1))
        ((pushWord G Z H a).atU u)
    have mem (j : Fin n) (a : Letters G H j.val) : f j a ∈ forms l (k+(n+1)) := by
      have hh := ih (n-(j.val+1)) (by omega) _ (word_form G l Z H hz h a)
      rw [show k+(j.val+1)+(n-(j.val+1)+1) = k+(n+1) by omega] at hh
      exact hh
    let P := forms l (k+(n+1))
    have ht := P.add_mem (extra_form G A l Z H hz h p s n) (P.sum_mem (t := univ)
      (fun j _ => P.sum_mem (t := univ) (fun a _ => mem j a)))
    convert ht using 1
    funext u
    rw [accumulate]
    simp only [Pi.add_apply,Finset.sum_apply]
    rfl

theorem low_form (hz : ∀ i e, (fun u => Z.z u i e) ∈ forms l 1)
    (n : ℕ) {k : ℕ} (h : H.degree l k) :
    (fun u => (collect (freq G Z u) n (H.atU u)).1) ∈ truncSpace l (k+n) := by
  induction n using Nat.strong_induction_on generalizing H k with
  | h n ih =>
    let f := fun (j : Fin n) (a : Letters G H j.val) (u : U) =>
      (collect (freq G Z u) (n-(j.val+1)) ((pushWord G Z H a).atU u)).1
    have mem (j : Fin n) (a : Letters G H j.val) : f j a ∈ truncSpace l (k+n) := by
      have hh := ih (n-(j.val+1)) (by omega) _ (word_form G l Z H hz h a)
      rw [show k+(j.val+1)+(n-(j.val+1)) = k+n by omega] at hh
      exact hh
    let P := truncSpace l (k+n)
    have inc : forms l k ≤ P := le_iSup (fun j : Fin (k+n+1) => forms l j.val) ⟨k,by omega⟩
    have ht := P.add_mem (inc (mean_form G l H h)) (P.sum_mem (t := univ)
      (fun j _ => P.sum_mem (t := univ) (fun a _ => mem j a)))
    convert ht using 1
    funext u
    rw [collect]
    simp only [Prod.fst_add,Prod.fst_sum,Pi.add_apply,Finset.sum_apply]
    rfl

#print axioms mean_form
#print axioms centered_form
#print axioms word_form
#print axioms last_form
#print axioms extra_form
#print axioms top_form
#print axioms low_form
end Kernel
