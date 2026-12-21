import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A rank obstruction for small supports in Typical Projections, Section 13.
    Coordinates have been chosen so the support contains the standard basis. -/
noncomputable section
namespace TransportAudit.Support
open Module

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  (X : ι → d → ℝ) (p : ι → ℝ) (r : d → ι)

/-- The weighted first moment of a scalar function on the support. -/
def moment : (ι → ℝ) →ₗ[ℝ] (d → ℝ) where
  toFun f i := ∑ a, p a * X a i * f a
  map_add' f g := by
    funext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

def restrictRows : (ι → ℝ) →ₗ[ℝ] (d → ℝ) where
  toFun f i := f (r i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constraints := (moment X p).prod (restrictRows r)

def zeroThird : Prop := ∀ i j k, ∑ a, p a * X a i * (X a j * X a k) = 0

variable (basis : ∀ i j, X (r i) j = if i = j then 1 else 0)
    (pos : ∀ a, 0 < p a) (third : zeroThird X p)
include basis pos third

theorem onto : Function.Surjective (constraints X p r) := by
  classical
  rintro ⟨s,t⟩
  let f : ι → ℝ := ∑ j : d, (s j / p (r j)) • Pi.single (r j) (1 : ℝ)
  have he (j i : d) : moment X p (Pi.single (r j) (1 : ℝ)) i =
      p (r j) * X (r j) i := by
    simp [moment, Pi.single_apply]
  have h₁ : moment X p f = s := by
    funext i
    simp only [f, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, basis]
    rw [Finset.sum_eq_single i]
    · simp [div_mul_cancel₀ _ (pos (r i)).ne']
    · intro j _ hj
      simp [hj]
    · simp
  let diag := fun i : d => fun a : ι => X a i * X a i
  have hd (i : d) : moment X p (diag i) = 0 := by
    funext j
    exact third j i i
  let g : ι → ℝ := ∑ i : d, (t i - f (r i)) • diag i
  refine ⟨f+g, Prod.ext ?_ ?_⟩
  · change moment X p (f+g) = s
    simp [g, h₁, hd]
  · change restrictRows r (f+g) = t
    funext j
    simp [restrictRows, g, Finset.sum_apply, diag, basis]

theorem rankIdentity :
    2 * Fintype.card d + finrank ℝ (LinearMap.ker (constraints X p r)) = Fintype.card ι := by
  have h := (constraints X p r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto X p r basis pos third), finrank_top, finrank_prod,
    finrank_pi, finrank_pi] at h
  rwa [two_mul]

theorem count : 2 * Fintype.card d ≤ Fintype.card ι :=
  (Nat.le_add_right _ _).trans_eq (rankIdentity X p r basis pos third)

/-- At most one pattern of mixed products can remain at size 2d+1. -/
theorem onePattern (small : Fintype.card ι ≤ 2 * Fintype.card d + 1) :
    ∃ v : ι → ℝ, ∀ j k : d, j ≠ k → ∃ c : ℝ, ∀ a, X a j * X a k = c * v a := by
  have hr := rankIdentity X p r basis pos third
  have hs : finrank ℝ (LinearMap.ker (constraints X p r)) ≤ 1 := by omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hs
  refine ⟨v.val, ?_⟩
  intro j k hjk
  let f := fun a => X a j * X a k
  have hf : f ∈ LinearMap.ker (constraints X p r) := by
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · funext i
      exact third i j k
    · funext i
      change X (r i) j * X (r i) k = 0
      by_cases h : i = j
      · subst i; simp [basis, hjk]
      · simp [basis, h]
  obtain ⟨c,hc⟩ := hv ⟨f,hf⟩
  exact ⟨c,fun a => (congrArg (fun w : LinearMap.ker (constraints X p r) => w.val a) hc).symm⟩


omit basis pos third [Fintype d] in
theorem mixedMem (hr : ∀ i j, X (r i) j = if i = j then 1 else 0)
    (ht : zeroThird X p) {j k : d} (hjk : j ≠ k) :
    (fun a => X a j * X a k) ∈ LinearMap.ker (constraints X p r) := by
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · funext i
    exact ht i j k
  · funext i
    change X (r i) j * X (r i) k = 0
    by_cases h : i = j
    · subst i; simp [hr, hjk]
    · simp [hr, h]

theorem minor (hs : Fintype.card ι ≤ 2 * Fintype.card d + 1)
    {f g : ι → ℝ} (hf : f ∈ LinearMap.ker (constraints X p r))
    (hg : g ∈ LinearMap.ker (constraints X p r)) (a b : ι) :
    f a * g b = f b * g a := by
  have hr := rankIdentity X p r basis pos third
  have hn : finrank ℝ (LinearMap.ker (constraints X p r)) ≤ 1 := by omega
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hn
  obtain ⟨c,hc⟩ := hv ⟨f,hf⟩
  obtain ⟨e,he⟩ := hv ⟨g,hg⟩
  have h₁ (x) : f x = c * v.val x :=
    (congrArg (fun w : LinearMap.ker (constraints X p r) => w.val x) hc).symm
  have h₂ (x) : g x = e * v.val x :=
    (congrArg (fun w : LinearMap.ker (constraints X p r) => w.val x) he).symm
  rw [h₁, h₁, h₂, h₂]
  ring

theorem noMixed (hs : Fintype.card ι ≤ 2 * Fintype.card d) (i j : d) (hij : i ≠ j) (a : ι) :
    X a i * X a j = 0 := by
  have hr := rankIdentity X p r basis pos third
  have hz : finrank ℝ (LinearMap.ker (constraints X p r)) = 0 := by omega
  obtain ⟨c,hc,he⟩ := Module.finrank_eq_zero_iff.mp hz ⟨_,mixedMem X p r basis third hij⟩
  have hh := congrArg (fun w : LinearMap.ker (constraints X p r) => w.val a) he
  change c * (X a i * X a j) = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left hc

end TransportAudit.Support
