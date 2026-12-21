import TransportAudit.Support
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A row with three nonzero coordinates requires too many disjoint sets of atoms. -/
noncomputable section
namespace TransportAudit.Support
open Module

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
  (X : ι → d → ℝ) (p : ι → ℝ) (r : d → ι)

private lemma doubleCount {J : Type*} [Fintype J] (f : J → ι → ℝ)
    (live : ∀ i, ∃ a b, a ≠ b ∧ f i a ≠ 0 ∧ f i b ≠ 0)
    (disj : ∀ i j a, f i a ≠ 0 → f j a ≠ 0 → i = j) :
    2 * Fintype.card J ≤ Fintype.card ι := by
  choose a b hab ha hb using live
  let g : Bool × J → ι := fun z => if z.1 then a z.2 else b z.2
  have hn (z) : f z.2 (g z) ≠ 0 := by
    dsimp [g]
    split <;> first | apply ha | apply hb
  have h : Function.Injective g := by
    rintro ⟨s,i⟩ ⟨t,j⟩ he
    have hij := disj i j _ (hn (s,i)) (he.symm ▸ hn (t,j))
    subst j
    cases s <;> cases t
    · rfl
    · exact (hab i he.symm).elim
    · exact (hab i he).elim
    · rfl
  simpa using Fintype.card_le_of_injective g h

omit [Fintype d] [DecidableEq d] in
lemma another {f : ι → ℝ} (pos : ∀ a, 0 < p a) (hm : moment X p f = 0)
    (i : d) (a : ι) (hx : X a i ≠ 0) (hf : f a ≠ 0) :
    ∃ b, a ≠ b ∧ f b ≠ 0 := by
  classical
  by_contra hb
  have h : (∑ z, p z * X z i * f z) = 0 := congrFun hm i
  rw [Finset.sum_eq_single a] at h
  · exact mul_ne_zero (mul_ne_zero (pos a).ne' hx) hf h
  · intro j _ hj
    have hz : f j = 0 := by
      by_contra hn
      exact hb ⟨j,hj.symm,hn⟩
    rw [hz,mul_zero]
  · simp

private lemma square_from_pairs {a b c A B C w : ℝ} (hb : B ≠ 0) (hc : C ≠ 0) (hw : w ≠ 0)
    (h₁ : a*b = w*(A*B)) (h₂ : a*c = w*(A*C)) (h₃ : b*c = w*(B*C)) :
    a*a = w*(A*A) := by
  apply mul_right_cancel₀ (mul_ne_zero hw (mul_ne_zero hb hc))
  calc a*a*(w*(B*C)) = a*b*(a*c) := by rw [← h₃]; ring
       _ = w*(A*A)*(w*(B*C)) := by rw [h₁,h₂]; ring

variable (basis : ∀ i j, X (r i) j = if i = j then 1 else 0)
    (pos : ∀ a, 0 < p a) (third : zeroThird X p)

include basis pos third in
theorem noTriple (small : Fintype.card ι ≤ 2 * Fintype.card d + 1)
    {i j k : d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (z : ι) (hi : X z i ≠ 0) (hj : X z j ≠ 0) (hk : X z k ≠ 0) : False := by
  let w := fun a => X a i * X a j / (X z i * X z j)
  have hz : w z = 1 := div_self (mul_ne_zero hi hj)
  have hw (l m : d) (hlm : l ≠ m) (a : ι) : X a l * X a m = w a * (X z l * X z m) := by
    have em := minor X p r basis pos third small
      (mixedMem X p r basis third hlm) (mixedMem X p r basis third hij) a z
    dsimp [w]
    field_simp
    linarith
  have hzero (l) : w (r l) = 0 := by
    by_cases h : l = i
    · subst l; simp [w,basis,hij]
    · simp [w,basis,h]
  have hwm : moment X p w = 0 := by
    have h := (LinearMap.mem_ker.mp (mixedMem X p r basis third hij))
    have h' : moment X p (fun a => X a i * X a j) = 0 := congrArg Prod.fst h
    have e : w = (X z i * X z j)⁻¹ • (fun a => X a i * X a j) := by
      funext a
      simp [w,div_eq_mul_inv,mul_comm]
    rw [e,map_smul,h',smul_zero]
  let f : Option d → ι → ℝ
    | none => w
    | some l => (fun a => X a l * X a l) - (X z l * X z l) • w
  have fs (l a) : f (some l) a = X a l * X a l - X z l * X z l * w a := rfl
  have kill (l a) (ha : w a ≠ 0) : f (some l) a = 0 := by
    rw [fs, mul_comm (X z l * X z l), sub_eq_zero]
    by_cases hli : l = i
    · subst l
      exact square_from_pairs hj hk ha (hw _ _ hij a) (hw _ _ hik a) (hw _ _ hjk a)
    by_cases hlj : l = j
    · subst l
      exact square_from_pairs hi hk ha (hw _ _ hij.symm a) (hw _ _ hjk a) (hw _ _ hik a)
    exact square_from_pairs hi hj ha (hw _ _ hli a) (hw _ _ hlj a) (hw _ _ hij a)
  have live : ∀ t, ∃ a b, a ≠ b ∧ f t a ≠ 0 ∧ f t b ≠ 0 := by
    rintro (_|l)
    · have hzn : w z ≠ 0 := by rw [hz]; exact one_ne_zero
      obtain ⟨b,hb,hb'⟩ := another X p pos hwm i z hi hzn
      exact ⟨z,b,hb,hzn,hb'⟩
    · have hm : moment X p (f (some l)) = 0 := by
        have hsq : moment X p (fun a => X a l * X a l) = 0 := by
          funext a
          exact third a l l
        simp only [f, map_sub, map_smul, hwm, hsq, smul_zero, sub_zero]
      have hfr : f (some l) (r l) ≠ 0 := by simp [fs,basis,hzero]
      obtain ⟨b,hb,hb'⟩ := another X p pos hm l (r l) (by simp [basis]) hfr
      exact ⟨r l,b,hb,hfr,hb'⟩
  have disj : ∀ l m a, f l a ≠ 0 → f m a ≠ 0 → l = m := by
    rintro (_|l) (_|m) a ha hb
    · rfl
    · exact (hb (kill m a ha)).elim
    · exact (ha (kill l a hb)).elim
    · by_contra hn
      have hlm : l ≠ m := fun e => hn (congrArg some e)
      have wa : w a = 0 := by
        by_contra he
        exact ha (kill l a he)
      have h := hw _ _ hlm a
      rw [wa, zero_mul] at h
      rcases mul_eq_zero.mp h with h₁|h₂
      · exact ha (by simp [fs,h₁,wa])
      · exact hb (by simp [fs,h₂,wa])
  have bound := doubleCount f live disj
  rw [Fintype.card_option] at bound
  omega

end TransportAudit.Support
