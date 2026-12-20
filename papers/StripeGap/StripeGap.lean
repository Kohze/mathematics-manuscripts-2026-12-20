/- Lean companion to "A uniform transfer gap with exponentially many low-energy states".
   Lean 4.34.1. The accompanying README pins Mathlib and lists verification limits. -/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Push

noncomputable section
namespace Stripe

-- On a j-bond only blank and j are identified by a common feature.
def key {I : Type} [DecidableEq I] (j : I) (a : Option I) : Option I :=
  if a = some j then none else a

theorem gram {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (k : A → B) (v : A → ℝ) :
    0 ≤ ∑ a, ∑ b, v a * v b * (if k a = k b then 1 else 0) := by
  have E : (∑ a, ∑ b, v a * v b * (if k a = k b then 1 else 0)) =
      ∑ i, (∑ a, if k a = i then v a else 0)^2 := by
    simp only [sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i a => ∑ b,
      (if k a = i then v a else 0) * (if k b = i then v b else 0))]
    apply Finset.sum_congr rfl
    intro a _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp [ite_mul, eq_comm (a := k b)]
  rw [E]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {m : ℕ}
abbrev State (m : ℕ) := Bool ⊕ Fin m
def step (v : State m → ℝ) : State m → ℝ
  | .inl _ => v (.inl true) + v (.inl false)
  | .inr j => v (.inr j)

theorem positive (v : State m → ℝ) : 0 ≤ ∑ a, v a * step v a := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [step]
  have h : 0 ≤ ∑ j : Fin m, v (.inr j) * v (.inr j) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  nlinarith [sq_nonneg (v (.inl true) + v (.inl false))]

theorem vacuum (v : State m → ℝ) :
    (∀ a, step v a = 2 * v a) ↔
      (v (.inl true) = v (.inl false) ∧ ∀ j, v (.inr j) = 0) := by
  constructor
  · intro h
    constructor
    · have h' := h (.inl true)
      simp only [step] at h'
      linarith
    · intro j
      have h' := h (.inr j)
      simp only [step] at h'
      linarith
  · rintro ⟨hl,hr⟩ (b|j)
    · cases b <;> simp [step, hl, two_mul]
    · simp [step, hr]

theorem spectrum (v : State m → ℝ) (nz : ∃ a, v a ≠ 0)
    (r : ℝ) (eig : ∀ a, step v a = r * v a) : r = 0 ∨ r = 1 ∨ r = 2 := by
  by_cases z : r = 0
  · exact Or.inl z
  have a := eig (.inl true)
  have b := eig (.inl false)
  simp only [step] at a b
  have h := mul_left_cancel₀ z (a.symm.trans b)
  obtain ⟨(i|j),ne⟩ := nz
  · right; right
    apply mul_right_cancel₀ (show v (.inl i) ≠ 0 from ne)
    cases i <;> linarith
  · right; left
    apply mul_right_cancel₀ ne
    simpa [step] using (eig (.inr j)).symm

def power (v : State m → ℝ) : ℕ → State m → ℝ
  | 0 => v
  | n+1 => step (power v n)

theorem left (v : State m → ℝ) (n : ℕ) (b : Bool) :
    power v (n+1) (.inl b) = 2^n * (v (.inl true) + v (.inl false)) := by
  induction n generalizing b with
  | zero => simp [power,step]
  | succ n ih =>
    rw [power, step, ih, ih, pow_succ]
    ring

theorem right (v : State m → ℝ) (n : ℕ) (j : Fin m) :
    power v n (.inr j) = v (.inr j) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem trace (m n : ℕ) :
    (∑ a : State m, power (fun b => if b = a then 1 else 0) (n+1) a)
    = 2^(n+1) + (m : ℝ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp [left, right, pow_succ]
  ring

#print axioms gram
#print axioms positive
#print axioms vacuum
#print axioms spectrum
#print axioms trace
end Stripe
end

noncomputable section
namespace ThirdLaw
open Real Filter Topology

def slab (N s : ℕ) (M : ℝ) :=
  log ((2^s + M) / 2^s) / N

theorem gap : 0 < log 2 ∧ 1 / (2 : ℝ) = exp (-log 2) := by
  exact ⟨log_pos (by norm_num), by rw [exp_neg, exp_log (by norm_num : (0:ℝ)<2),one_div]⟩

theorem cost (N s : ℕ) {M : ℝ} (hN : 0 < N) (hm : (2:ℝ)^N-1 ≤ M) :
    (1-(s:ℝ)/N)*log 2 ≤ slab N s M := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have he : (2:ℝ)^N ≤ 2^s+M := by linarith
  have hp : (0:ℝ) < 2^N := by positivity
  have hl := log_le_log hp he
  unfold slab
  rw [log_div (ne_of_gt (hp.trans_le he)) (by positivity), log_pow]
  rw [log_pow] at hl
  rw [sub_mul, one_mul, div_mul_eq_mul_div, le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
  linarith

theorem obstruction (N s : ℕ) {M a : ℝ} (hN : 0 < N) (hm : (2:ℝ)^N-1 ≤ M)
    (ha : a < 1) (hs : (s:ℝ) ≤ a*N) :
    0 < (1-a)*log 2 ∧ (1-a)*log 2 ≤ slab N s M := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  exact ⟨mul_pos (sub_pos.mpr ha) gap.1,
    le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left ((div_le_iff₀ hn).mpr hs) 1) gap.1.le) (cost N s hN hm)⟩

theorem noH2 {a : ℝ} (ha : a < 1) (N s : ℕ → ℕ) (M : ℕ → ℝ)
    (hN : ∀ᶠ i in atTop, 0 < N i)
    (hs : ∀ᶠ i in atTop, (s i : ℝ) ≤ a * N i)
    (hm : ∀ᶠ i in atTop, (2:ℝ)^(N i)-1 ≤ M i) :
    ¬ Tendsto (fun i => slab (N i) (s i) (M i)) atTop (𝓝 0) := by
  intro h
  have hv := h.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr ha) gap.1))
  obtain ⟨i, iN, is', im, il⟩ := (hN.and (hs.and (hm.and hv))).exists
  exact (not_lt.mpr (obstruction _ _ iN im ha is').2) il

theorem upper (N s : ℕ) (hN : 0 < N) :
    slab N s ((2:ℝ)^N - 1) ≤ log 2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have hL : (1:ℝ) ≤ 2^N := one_le_pow₀ (by norm_num)
  have h : ((2:ℝ)^s + (2^N-1)) / 2^s ≤ 2^N := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^s)).mpr
    nlinarith
  have u := log_le_log (div_pos (by linarith) (by positivity)) h
  rw [log_pow] at u
  exact (div_le_iff₀ hn).mpr (by linarith)

theorem circle (s : ℕ) : Tendsto (fun L : ℕ => slab L s ((2:ℝ)^L-1))
    atTop (𝓝 (log 2)) := by
  have h : Tendsto (fun L : ℕ => (1-(s:ℝ)/L)*log 2) atTop (𝓝 (log 2)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := (s:ℝ)) tendsto_natCast_atTop_atTop)).mul_const (log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun i hi => cost i s hi le_rfl)
    ((eventually_gt_atTop 0).mono fun i hi => upper i s hi)

#print axioms gap
#print axioms obstruction
#print axioms noH2
#print axioms circle
end ThirdLaw
end

noncomputable section
namespace Planes
open Function
variable {I : Type} [DecidableEq I] [Fintype I] {n : I → ℕ}
abbrev Box (n : I → ℕ) := (i : I) → Fin (n i)
abbrev Family (n : I → ℕ) := Option (Σ i : I, {S : Finset (Fin (n i)) // S ≠ ∅})

-- This is the closure of the nearest-neighbour rule along each cyclic coordinate line.
def Legal (f : Box n → Option I) : Prop :=
  ∀ x i, f x = some i → ∀ j, i ≠ j → ∀ b, f (update x j b) = some i

omit [Fintype I] in
theorem localRule {f : Box n → Option I} (edge : ∀ i, Fin (n i) → Fin (n i) → Prop)
    (connected : ∀ i a b, Relation.ReflTransGen (edge i) a b) :
    Legal f ↔ ∀ x i, f x = some i → ∀ j, i ≠ j → ∀ b, edge j (x j) b →
      f (update x j b) = some i := by
  constructor
  · exact fun h x i hx j hij b _ => h x i hx j hij b
  · intro h x i hx j hij b
    have e := connected j (x j) b
    induction e with
    | refl => simpa using hx
    | @tail a b _ hab ih =>
      have u := h (update x j a) i ih j hij b (by simpa using hab)
      simpa using u

theorem plane {f : Box n → Option I} (h : Legal f) {x y : Box n} {i : I}
    (hi : f x = some i) (hxy : x i = y i) : f y = some i := by
  suffices ∀ S : Finset I, ∀ z : Box n, f z = some i → z i = y i →
      (∀ j, j ∉ S → z j = y j) → f y = some i from
    this Finset.univ x hi hxy (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz _ hz'
    have e : z = y := funext fun j => hz' j (by simp)
    exact e ▸ hz
  | @insert j S _ ih =>
    intro z hz eq ha
    by_cases hij : i = j
    · apply ih z hz eq
      intro k hk
      by_cases hki : k = i
      · subst k; exact eq
      · exact ha k (by simp [← hij, hki, hk])
    · apply ih (update z j (y j)) (h z i hz j hij _)
      · rwa [update_of_ne hij]
      · intro k hk
        by_cases hkj : k = j
        · subst k; exact update_self _ _ _
        · rw [update_of_ne hkj]; exact ha k (by simp [hkj,hk])

theorem common {f : Box n → Option I} (h : Legal f) {x y : Box n} {i j : I}
    (hi : f x = some i) (hj : f y = some j) : i = j := by
  by_contra hij
  have a := h x i hi j hij (y j)
  have b := plane (y := update x j (y j)) h hj (by rw [update_self])
  exact hij (Option.some.inj (a.symm.trans b))

def paint : Family n → Box n → Option I
  | none, _ => none
  | some ⟨i,S⟩, x => if x i ∈ S.val then some i else none

omit [Fintype I] in
theorem paints (c : Family n) : Legal (paint c) := by
  rintro x i h j hij b
  rcases c with _|⟨k,S⟩
  · contradiction
  · simp only [paint] at h ⊢
    split at h
    · obtain rfl := Option.some.inj h
      rw [update_of_ne hij]
      simp_all
    · contradiction

theorem covers {f : Box n → Option I} (h : Legal f) : ∃ c : Family n, paint c = f := by
  classical
  by_cases a : ∃ x i, f x = some i
  · obtain ⟨x,i,hi⟩ := a
    let S := Finset.univ.filter fun t => f (update x i t) = some i
    have mem : ∀ y : Box n, y i ∈ S ↔ f y = some i := by
      intro y
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h' => plane h h' (update_self _ _ _),
             fun h' => plane h h' (by rw [update_self])⟩
    refine ⟨some ⟨i, S, Finset.nonempty_iff_ne_empty.mp ⟨x i, (mem x).mpr hi⟩⟩, ?_⟩
    funext y
    simp only [paint, mem]
    cases he : f y with
    | none => simp
    | some j => simp [common h hi he]
  · refine ⟨none, ?_⟩
    funext y
    cases he : f y with
    | none => rfl
    | some j => exact (a ⟨y,j,he⟩).elim

variable [∀ i, NeZero (n i)]

omit [Fintype I] in
theorem visible (i : I) (S : {S : Finset (Fin (n i)) // S ≠ ∅}) :
    ∃ x : Box n, paint (some ⟨i,S⟩) x = some i := by
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr S.property
  exact ⟨update (fun _ => 0) i t, by simp [paint,ht]⟩

omit [Fintype I] in
theorem inject : Injective (paint (n := n)) := by
  rintro (_|⟨i,S⟩) (_|⟨j,T⟩) h
  · rfl
  · obtain ⟨x,hx⟩ := visible j T
    rw [← h] at hx
    contradiction
  · obtain ⟨x,hx⟩ := visible i S
    rw [h] at hx
    contradiction
  · obtain ⟨x,hx⟩ := visible i S
    rw [h] at hx
    simp only [paint] at hx
    split at hx
    · obtain rfl := Option.some.inj hx
      have e : S.val = T.val := by
        ext t
        have g := congrFun h (update (fun _ => 0) _ t)
        simp only [paint, update_self] at g
        split at g <;> split at g <;> simp_all
      rw [Subtype.ext e]
    · contradiction

open Classical in
theorem count (n : I → ℕ) [∀ i, NeZero (n i)] :
    Fintype.card {f : Box n → Option I // Legal f} = (∑ i, (2^(n i)-1)) + 1 := by
  let g : Family n → {f : Box n → Option I // Legal f} := fun c => ⟨paint c, paints c⟩
  have bij : Bijective g := by
    constructor
    · exact fun _ _ e => inject (congrArg Subtype.val e)
    · intro f
      obtain ⟨c,hc⟩ := covers f.property
      exact ⟨c, Subtype.ext hc⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g bij)]
  unfold Family
  rw [Fintype.card_option, Fintype.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_subtype_compl (fun S : Finset (Fin (n i)) => S = ∅)]
  simp

#print axioms localRule
#print axioms plane
#print axioms common
#print axioms count
end Planes
end

noncomputable section
namespace Slice
open Function Planes Stripe
variable {I : Type} [Fintype I] [DecidableEq I] {n : I → ℕ}

-- The temporal mark is 'some none', spatial marks are 'some (some i)'.
-- With each coordinate line connected, this expresses the spatial constraints.
def Allowed (u : Box n → Option (Option I)) : Prop :=
  ∀ x a, u x = some a → ∀ j, a ≠ some j → ∀ b, u (update x j b) = some a

theorem timeOnly {u : Box n → Option (Option I)} (h : Allowed u)
    {x : Box n} (hx : u x = some none) : ∀ y, u y = some none := by
  intro y
  suffices ∀ S : Finset I, ∀ z : Box n, u z = some none →
      (∀ j, j ∉ S → z j = y j) → u y = some none from
    this Finset.univ x hx (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz ha
    have e : z = y := funext fun j => ha j (by simp)
    exact e ▸ hz
  | @insert j S _ ih =>
    intro z hz ha
    apply ih (update z j (y j)) (h z none hz j (by simp) _)
    intro k hk
    by_cases hkj : k = j
    · subst k; exact update_self _ _ _
    · rw [update_of_ne hkj]; exact ha k (by simp [hkj,hk])

abbrev Pattern (n : I → ℕ) := Σ i : I, {S : Finset (Fin (n i)) // S ≠ ∅}
def mult (n : I → ℕ) := ∑ i, (2^(n i)-1 : ℕ)

def idx (n : I → ℕ) : Pattern n ≃ Fin (mult n) :=
  Fintype.equivFinOfCardEq (by
    unfold Pattern mult
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.card_subtype_compl (fun S : Finset (Fin (n i)) => S = ∅)]
    simp)

def label : State (mult n) → Family n
  | .inl _ => none
  | .inr j => some ((idx n).symm j)

def read (s : State (mult n)) (x : Box n) : Option (Option I) :=
  if s = .inl true then some none else Option.map some (paint (label s) x)

theorem legal (s : State (mult n)) : Allowed (read s) := by
  intro x a h j hj b
  by_cases e : s = .inl true
  · simp [read,e] at h ⊢
    exact h
  · simp only [read,ite_eq_right e] at h ⊢
    cases hx : paint (label s) x with
    | none => simp [hx] at h
    | some i =>
      simp [hx] at h
      subst a
      rw [paints (label s) x i hx j (by simpa using hj) b]
      rfl

theorem complete {u : Box n → Option (Option I)} (h : Allowed u) :
    ∃ s : State (mult n), read s = u := by
  by_cases t : ∃ x, u x = some none
  · obtain ⟨x,hx⟩ := t
    exact ⟨.inl true, funext fun y => by simp [read,timeOnly h hx y]⟩
  let f : Box n → Option I := fun x => (u x).join
  have inv : ∀ x, Option.map some (f x) = u x := by
    intro x
    rcases hx : u x with _|(_|i)
    · simp [f,hx]
    · exact (t ⟨x,hx⟩).elim
    · simp [f,hx]
  have ok : Legal f := by
    intro x i hx j h' b
    have e : u x = some (some i) := by rw [← inv x, hx]; rfl
    have he := h x (some i) e j (by simpa using h') b
    simp [f,he]
  obtain ⟨c,hc⟩ := covers ok
  rcases c with _|c
  · exact ⟨.inl false, funext fun y => by simp [read,label,hc,inv]⟩
  · exact ⟨.inr (idx n c), funext fun y => by simp [read,label,hc,inv]⟩

theorem features (s : State (mult n)) (x : Box n) :
    key none (read s x) = Option.map some (paint (label s) x) := by
  by_cases e : s = .inl true
  · simp [e,read,label,paint,key]
  · simp only [read,ite_eq_right e]
    cases paint (label s) x <;> simp [key]

variable [∀ i, NeZero (n i)]

def cross (s t : State (mult n)) : Prop :=
  ∀ x : Box n, key none (read s x) = key none (read t x)

theorem bond (s t : State (mult n)) : cross s t ↔ label s = label t := by
  constructor
  · intro h
    apply Planes.inject
    funext x
    have a := h x
    rw [features,features] at a
    cases hx : paint (label s) x <;> cases hy : paint (label t) x <;>
      simp_all
  · intro h x
    rw [features,features,h]

theorem unique : Injective (read (n := n)) := by
  intro s t e
  have h := (bond s t).mp (by intro x; rw [e])
  rcases s with b|i <;> rcases t with c|j
  · have a := congrFun e (fun _ => 0)
    cases b <;> cases c <;> simp_all [read,label,paint]
  · simp [label] at h
  · simp [label] at h
  · simp [label] at h
    exact congrArg Sum.inr h

open Classical in
theorem action (v : State (mult n) → ℝ) (s : State (mult n)) :
    (∑ t, if cross s t then v t else 0) = step v s := by
  simp_rw [bond]
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  rcases s with b|i <;> simp [step,label]

omit [DecidableEq I] [∀ i, NeZero (n i)] in
theorem multiplicity (i : I) {N : ℕ} (h : N ≤ n i) :
    (2:ℝ)^N-1 ≤ mult n := by
  have a : 2^N ≤ (2:ℕ)^(n i) := Nat.pow_le_pow_right (by decide) h
  have b : 2^(n i)-1 ≤ mult n :=
    Finset.single_le_sum (f := fun j => (2:ℕ)^(n j)-1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have c : (2:ℕ)^N ≤ mult n + 1 := by omega
  have d : (2:ℝ)^N ≤ (mult n : ℝ) + 1 := by exact_mod_cast c
  linarith

open Classical in
def transfer (v : State (mult n) → ℝ) (s : State (mult n)) : ℝ :=
  ∑ t, if cross s t then v t else 0

def iterate (v : State (mult n) → ℝ) : ℕ → State (mult n) → ℝ
  | 0 => v
  | m+1 => transfer (iterate v m)

theorem power_eq (v : State (mult n) → ℝ) (m : ℕ) :
    iterate v m = power v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate,power,ih]
    exact funext fun s => action _ s

def Z (n : I → ℕ) (s : ℕ) : ℝ :=
  ∑ a : State (mult n), iterate (n := n) (fun b => if b = a then 1 else 0) s a

theorem actualTrace (s : ℕ) : Z n (s+1) = 2^(s+1)+(mult n : ℝ) := by
  unfold Z
  simp_rw [power_eq]
  exact Stripe.trace _ _

theorem h2fails {N s : ℕ} (i : I) (hn : N ≤ n i) (hN : 0 < N)
    (hs : 0 < s) {a : ℝ} (ha : a < 1) (bound : (s:ℝ) ≤ a*N) :
    0 < (1-a)*Real.log 2 ∧
    (1-a)*Real.log 2 ≤ Real.log (Z n s / 2^s) / N := by
  cases s with
  | zero => contradiction
  | succ t =>
    rw [actualTrace]
    exact ThirdLaw.obstruction _ _ hN (multiplicity i hn) ha bound

open Filter Topology
theorem actualCircle {s : ℕ} (hs : 0 < s) :
    Tendsto (fun L : ℕ => Real.log (Z (fun _ : Unit => L) s / 2^s) / L)
      atTop (𝓝 (Real.log 2)) := by
  apply (ThirdLaw.circle s).congr'
  filter_upwards [eventually_gt_atTop 0] with L hL
  let inst : NeZero L := ⟨hL.ne'⟩
  cases s with
  | zero => contradiction
  | succ t =>
    rw [actualTrace]
    have h : (1:ℕ) ≤ 2^L := Nat.one_le_pow L 2 (by decide)
    simp [mult, ThirdLaw.slab, Nat.cast_sub h]

#print axioms legal
#print axioms complete
#print axioms unique
#print axioms bond
#print axioms action
#print axioms multiplicity
#print axioms actualTrace
#print axioms h2fails
#print axioms actualCircle
end Slice
end

noncomputable section
namespace Periodic
open Function Stripe Planes

-- Undirected nearest neighbours on a cyclic coordinate of length m.
def adj {m : ℕ} (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
    (a.val + 1 = m ∧ b.val = 0) ∨ (b.val + 1 = m ∧ a.val = 0)

theorem connected {m : ℕ} (a b : Fin m) : Relation.ReflTransGen adj a b := by
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
  have both (t : Fin m) : Relation.ReflTransGen adj z t ∧ Relation.ReflTransGen adj t z := by
    obtain ⟨t,ht⟩ := t
    induction t with
    | zero => exact ⟨.refl,.refl⟩
    | succ t ih =>
      obtain ⟨l,r⟩ := ih (by omega)
      exact ⟨l.tail (.inl rfl), r.head (.inr (.inl rfl))⟩
  exact (both a).2.trans (both b).1

variable {I A : Type} [DecidableEq I] [DecidableEq A] {n : I → ℕ}
def Edges (axis : I → A) (f : Box n → Option A) : Prop :=
  ∀ x j b, adj (x j) b → key (axis j) (f x) = key (axis j) (f (update x j b))

theorem closure (axis : I → A) (f : Box n → Option A) :
    Edges axis f ↔ ∀ x a, f x = some a → ∀ j, a ≠ axis j → ∀ b,
      f (update x j b) = some a := by
  constructor
  · intro h x a hx j ne b
    have e := connected (x j) b
    induction e with
    | refl => simpa using hx
    | @tail c d _ cd ih =>
      have t := h (update x j c) j d (by simpa using cd)
      rw [ih, update_idem] at t
      simp only [key, Option.some.injEq, ite_eq_right ne] at t
      split at t
      · contradiction
      · exact t.symm
  · intro h x j b _
    have back (a : A) (hy : f (update x j b) = some a) (ne : a ≠ axis j) :
        f x = some a := by simpa using h _ a hy j ne (x j)
    by_cases e : f x = some (axis j) ∨ f x = none
    · have r : f (update x j b) = some (axis j) ∨ f (update x j b) = none := by
        cases hy : f (update x j b) with
        | none => exact Or.inr rfl
        | some a =>
          by_cases ha : a = axis j
          · exact Or.inl (congrArg some ha)
          · have p := back a hy ha
            rcases e with e|e <;> simp_all
      rcases e with e|e <;> rcases r with r|r <;> simp [key,e,r]
    · cases hx : f x with
      | none => exact (e (.inr hx)).elim
      | some a =>
        have ne : a ≠ axis j := by intro eq; exact e (.inl (eq ▸ hx))
        rw [h x a hx j ne b]

theorem full (f : Box n → Option I) : Edges id f ↔ Legal f := closure id f

theorem spatial (u : Box n → Option (Option I)) :
    Edges some u ↔ Slice.Allowed u := closure some u

open Classical in
theorem torusCount [Fintype I] (n : I → ℕ) [∀ i, NeZero (n i)] :
    Fintype.card {f : Box n → Option I // Edges id f} = (∑ i, (2^(n i)-1)) + 1 := by
  have e : (fun f : Box n → Option I => Edges id f) = Legal :=
    funext fun f => propext (full f)
  convert Planes.count n using 2
  exact congrArg Subtype e

theorem excited {m : ℕ} (v : State m → ℝ) :
    (∀ a, step v a = v a) ↔ (v (.inl true) = 0 ∧ v (.inl false) = 0) := by
  constructor
  · intro h
    have a := h (.inl true)
    have b := h (.inl false)
    simp only [step] at a b
    constructor <;> linarith
  · rintro ⟨a,b⟩ (c|j)
    · cases c <;> simp [step,a,b]
    · rfl

open Classical in
theorem torusTrace [Fintype I] (w : Option I → ℕ) [∀ i, NeZero (w i)] :
    (Fintype.card {f : Box w → Option (Option I) // Edges id f} : ℝ) =
      Slice.Z (fun i => w (some i)) (w none) := by
  let n : I → ℕ := fun i => w (some i)
  have he : ∀ i, NeZero (n i) := fun i => inferInstanceAs (NeZero (w (some i)))
  rw [torusCount,Fintype.sum_option]
  change ((2^(w none)-1 + Slice.mult n + 1 : ℕ) : ℝ) = Slice.Z n (w none)
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (w none))
  rw [hs, Slice.actualTrace]
  have h : (1:ℕ) ≤ 2^(s+1) := Nat.one_le_pow _ 2 (by decide)
  rw [show 2^(s+1)-1 + Slice.mult n + 1 = 2^(s+1) + Slice.mult n by omega]
  push_cast
  rfl

#print axioms torusTrace
#print axioms connected
#print axioms full
#print axioms spatial
#print axioms torusCount
#print axioms excited
end Periodic
end

