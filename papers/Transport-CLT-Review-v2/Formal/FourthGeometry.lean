import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
noncomputable section
namespace FourthGeometry

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] 

/-- Pairing against a sum of coordinates in a finite weighted L² space. -/
theorem pair_sum (w y : Ω → ℝ) (x : ι → Ω → ℝ) (a : ι → ℝ) :
    (∑ o, w o * y o * ∑ k, a k * x k o) = ∑ k, a k * ∑ o, w o * y o * x k o := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι]

/-- Exact defect of the weighted orthogonal projection. -/
theorem projection (w y : Ω → ℝ) (x : ι → Ω → ℝ)
    (hx : ∀ j k, ∑ o, w o * x j o * x k o = if j = k then 1 else 0)
    (a : ι → ℝ) (ha : ∀ k, a k = ∑ o, w o * y o * x k o) :
    (∑ o, w o * (y o - ∑ k, a k * x k o)^2) + (∑ k, (a k)^2) = ∑ o, w o * (y o)^2 := by
  let f : Ω → ℝ := fun o => ∑ k, a k * x k o
  have hpair : ∀ j, (∑ o, w o * f o * x j o) = a j := by
    intro j
    calc
      _ = ∑ o, w o * x j o * ∑ k, a k * x k o := by
          refine sum_congr rfl fun o _ => ?_
          dsimp [f]
          ring
      _ = _ := by rw [pair_sum]; simp [hx]
  have hy : (∑ o, w o * y o * f o) = ∑ k, (a k)^2 := by
    dsimp [f]
    rw [pair_sum]
    exact sum_congr rfl fun k _ => by rw [← ha k, sq]
  have hf : (∑ o, w o * f o * f o) = ∑ k, (a k)^2 := by
    rw [show (∑ o, w o * f o * f o) = ∑ k, a k * ∑ o, w o * f o * x k o from
      pair_sum w f x a]
    exact sum_congr rfl fun k _ => by rw [hpair, sq]
  have he : (∑ o, w o * (y o - f o)^2) =
      (∑ o, w o * (y o)^2) - 2*(∑ o, w o * y o * f o) + (∑ o, w o * f o * f o) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change (∑ o, w o * (y o - f o)^2) + _ = _
  rw [he, hy, hf]
  ring

section Simplex

variable (w : Ω → ℝ) (x : ι → Ω → ℝ)

def moment (i j k : ι) : ℝ := ∑ o, w o * x i o * x j o * x k o

def normSq (o : Ω) : ℝ := ∑ i, (x i o)^2

def fourth : ℝ := ∑ o, w o * (normSq x o)^2

def energy : ℝ := ∑ i, ∑ j, ∑ k, (moment w x i j k)^2

def err (i j : ι) (o : Ω) : ℝ :=
  x i o * x j o - (if i = j then 1 else 0) - ∑ k, moment w x i j k * x k o

def defect : ℝ := ∑ i, ∑ j, ∑ o, w o * (err w x i j o)^2

variable (hn : ∑ o, w o = 1) (hm : ∀ k, ∑ o, w o * x k o = 0)
variable (hx : ∀ j k, ∑ o, w o * x j o * x k o = if j = k then 1 else 0)

include hn hm hx in
theorem pair_identity (i j : ι) :
    (∑ o, w o * (err w x i j o)^2) + (∑ k, (moment w x i j k)^2) +
      (if i = j then 1 else 0) = ∑ o, w o * (x i o)^2 * (x j o)^2 := by
  let c : ℝ := if i = j then 1 else 0
  let y := fun o => x i o * x j o - c
  have ha : ∀ k, moment w x i j k = ∑ o, w o * y o * x k o := by
    intro k
    have e : (∑ o, w o * y o * x k o) = moment w x i j k - c * ∑ o, w o * x k o := by
      unfold moment
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by dsimp [y]; ring
    rw [e, hm, mul_zero, sub_zero]
  have e : (∑ o, w o * (y o)^2) = (∑ o, w o * (x i o)^2 * (x j o)^2) -
      2*c * (∑ o, w o * x i o * x j o) + c^2 * ∑ o, w o := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by dsimp [y]; ring
  change (∑ o, w o * (y o - ∑ k, moment w x i j k * x k o)^2) + _ + _ = _
  rw [projection w y x hx _ ha, e, hx, hn]
  dsimp [c]
  split <;> ring

include hn hm hx in
theorem cubic_identity :
    defect w x + energy w x + (Fintype.card ι : ℝ) = fourth w x := by
  have h := fun i j => pair_identity w x hn hm hx i j
  have hsum : (∑ i, ∑ j, ((∑ o, w o * (err w x i j o)^2) +
      (∑ k, (moment w x i j k)^2) + (if i = j then 1 else 0))) =
      ∑ i, ∑ j, ∑ o, w o * (x i o)^2 * (x j o)^2 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hsum
  unfold defect energy
  rw [hsum]
  unfold fourth normSq
  calc
    _ = ∑ i, ∑ o, ∑ j, w o * (x i o)^2 * (x j o)^2 :=
          sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      simp only [← mul_sum, ← sum_mul]
      ring

include hx in
theorem second_moment : ∑ o, w o * normSq x o = (Fintype.card ι : ℝ) := by
  unfold normSq
  simp only [mul_sum, sq, ← mul_assoc]
  rw [sum_comm]
  simp [hx]

include hn hx in
theorem radial_identity : (∑ o, w o * (normSq x o - Fintype.card ι)^2) +
    (Fintype.card ι : ℝ)^2 = fourth w x := by
  have he : (∑ o, w o * (normSq x o - Fintype.card ι)^2) = fourth w x -
      2*(Fintype.card ι : ℝ)*(∑ o, w o * normSq x o) + (Fintype.card ι : ℝ)^2*∑ o, w o := by
    unfold fourth
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, hn, second_moment w x hx]
  ring

include hn hm hx in
theorem cubic_budget (hw : ∀ o, 0 ≤ w o) :
    energy w x ≤ fourth w x - (Fintype.card ι : ℝ) := by
  have h : 0 ≤ defect w x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun o _ =>
      mul_nonneg (hw o) (sq_nonneg _)
  linarith only [cubic_identity w x hn hm hx, h]

include hn hm hx in
theorem equality_rel (hw : ∀ o, 0 < w o)
    (h : energy w x = fourth w x - (Fintype.card ι : ℝ)) :
    ∀ i j o, x i o * x j o - (if i = j then 1 else 0) =
      ∑ k, moment w x i j k * x k o := by
  have hd : defect w x = 0 := by linarith only [cubic_identity w x hn hm hx, h]
  have hp : ∀ i j o, 0 ≤ w o * (err w x i j o)^2 :=
    fun i j o => mul_nonneg (hw o).le (sq_nonneg _)
  intro i j o
  unfold defect at hd
  have hi := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ =>
      sum_nonneg fun c _ => hp a b c)).mp hd i (mem_univ i)
  have hj := (sum_eq_zero_iff_of_nonneg (fun b _ =>
      sum_nonneg fun c _ => hp i b c)).mp hi j (mem_univ j)
  have ho := (sum_eq_zero_iff_of_nonneg (fun c _ => hp i j c)).mp hj o (mem_univ o)
  have h0 := (mul_eq_zero.mp ho).resolve_left (hw o).ne'
  have := sq_eq_zero_iff.mp h0
  exact sub_eq_zero.mp this

omit [DecidableEq ι] [Fintype ι] in
theorem permute (i j k : ι) : moment w x i j k = moment w x i k j := by
  unfold moment
  exact sum_congr rfl fun _ _ => by ring

/-- Symmetry of the third tensor turns the equality relations into a condition on
each distinct pair of support points. No bound on support size is assumed. -/
theorem simplex_pair
    (he : ∀ i j o, x i o * x j o - (if i = j then 1 else 0) =
      ∑ k, moment w x i j k * x k o)
    (p q : Ω) (hd : ∃ i, x i p ≠ x i q) :
    ∑ j, x j p * x j q = -1 := by
  obtain ⟨i, hi⟩ := hd
  have h : ∀ a b, x i a * (∑ j, x j a * x j b) - x i b =
       ∑ j, ∑ k, moment w x i j k * x k a * x j b := by
    intro a b
    have e : (∑ j, (if i = j then (1:ℝ) else 0) * x j b) = x i b := by
      simp [ite_mul]
    conv_lhs => rhs; rw [← e]
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← he]
    ring
  have e : x i p * (∑ j, x j p * x j q) - x i q =
      x i q * (∑ j, x j q * x j p) - x i p := by
    rw [h, h, sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
      rw [permute w x i k j]; ring
  have hr : (∑ j, x j q * x j p) = ∑ j, x j p * x j q :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [hr] at e
  have hz : (x i p - x i q) * ((∑ j, x j p * x j q) + 1) = 0 := by
    linarith only [e]
  linarith only [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi)]

include hn hm hx in
theorem extremal_support (hw : ∀ o, 0 < w o)
    (hinj : ∀ p q : Ω, p ≠ q → ∃ i, x i p ≠ x i q)
    (hr : fourth w x = (Fintype.card ι : ℝ)^2)
    (hc : energy w x = fourth w x - (Fintype.card ι : ℝ)) :
    (∀ p, normSq x p = (Fintype.card ι : ℝ)) ∧
    (∀ p q, p ≠ q → (∑ j, x j p * x j q) = -1) ∧
    (∀ p, w p * ((Fintype.card ι : ℝ) + 1) = 1) ∧
    (Fintype.card Ω : ℝ) = (Fintype.card ι : ℝ) + 1 := by
  classical
  have he := equality_rel w x hn hm hx hw hc
  have heq : ∀ p q, p ≠ q → (∑ j, x j p * x j q) = -1 :=
    fun p q h => simplex_pair w x he p q (hinj p q h)
  have he2 : ∀ p, normSq x p = (Fintype.card ι : ℝ) := by
    intro p
    have hz : (∑ o, w o * (normSq x o - Fintype.card ι)^2) = 0 := by
      linarith only [radial_identity w x hn hx, hr]
    have hp := (sum_eq_zero_iff_of_nonneg (fun o _ =>
      mul_nonneg (hw o).le (sq_nonneg _))).mp hz p (mem_univ p)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hp).resolve_left (hw p).ne'))
  have he3 : ∀ p, w p * ((Fintype.card ι : ℝ) + 1) = 1 := by
    intro p
    have e : (∑ q, w q * ∑ j, x j p * x j q) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      calc
        _ = x j p * ∑ q, w q * x j q := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hm, mul_zero]
    have g : (∑ q, w q * ((∑ j, x j p * x j q) + 1)) = 1 := by
      simp only [mul_add, mul_one, sum_add_distrib, e, hn, zero_add]
    rw [sum_eq_single p] at g
    · rw [← he2 p]
      simpa only [← sq, normSq] using g
    · intro q _ hq
      rw [heq p q (Ne.symm hq)]
      ring
    · simp
  refine ⟨he2, heq, he3, ?_⟩
  have e := sum_congr (s₁ := (univ : Finset Ω)) rfl (fun p _ => he3 p)
  rw [← sum_mul, hn, one_mul] at e
  simpa using e.symm

end Simplex

/-- Criterion for a lattice parallelepiped to consist of nearest representatives.
G is a Gram matrix of columns. A coordinate c describes a point in the box.
The comparison is twice the pairing with a lattice vector versus its square. -/
def boxTest (G : ι → ι → ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ i, -1 ≤ 2*c i ∧ 2*c i ≤ 1) → ∀ u : ι → ℤ,
  (∑ j, ∑ i, 2*c i * (u j : ℝ) * G i j) ≤
      ∑ j, ∑ i, (u i : ℝ) * (u j : ℝ) * G i j

theorem box_requires_diagonal (G : ι → ι → ℝ) (h : boxTest G)
    (i j : ι) (hne : i ≠ j) : G i j = 0 := by
  have he : ∀ a : ℝ, -1 ≤ a → a ≤ 1 → G j j + a * G i j ≤ G j j := by
    intro a ha hb
    let c := fun k : ι => ((if k = j then 1 else 0) + (if k = i then a else 0))/2
    let u := fun k : ι => if k = j then (1:ℤ) else 0
    have hc : ∀ k, -1 ≤ 2*c k ∧ 2*c k ≤ 1 := by
      intro k
      dsimp [c]
      by_cases hj : k = j
      · subst k
        simp [Ne.symm hne]
      · by_cases hi : k = i <;> simp [hj,hi,hne]
        constructor <;> linarith
    have ht := h c hc u
    have hmain : (∑ k, 2*c k * G k j) ≤ G j j := by
      simpa [u, mul_ite, ite_mul] using ht
    calc
      _ = ∑ k, 2*c k * G k j := by
        have h1 : ∀ k, 2*c k * G k j = (if k = j then G k j else 0)
          + (if k = i then a * G k j else 0) := by
          intro k
          dsimp [c]
          rw [show (2:ℝ) * (( (if k = j then 1 else 0) +
            (if k = i then a else 0))/2) = (if k = j then 1 else 0) + (if k = i then a else 0) by ring]
          simp [add_mul, ite_mul]
        simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      _ ≤ _ := hmain
  linarith only [he 1 (by norm_num) le_rfl, he (-1) le_rfl (by norm_num)]

theorem diagonal_suffices (G : ι → ι → ℝ) (h : ∀ i j, i ≠ j → G i j = 0)
    (hpos : ∀ i, 0 ≤ G i i) : boxTest G := by
  intro c hc u
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  by_cases hij : i = j
  · subst i
    refine mul_le_mul_of_nonneg_right ?_ (hpos j)
    by_cases hz : u j = 0
    · simp [hz]
    rcases lt_or_gt_of_ne hz with hn | hp
    · have hneg : (u j : ℝ) ≤ -1 := by exact_mod_cast (show u j ≤ -1 by omega)
      exact mul_le_mul_of_nonpos_right (hneg.trans (hc j).1) (by linarith)
    · have hpl : (1:ℝ) ≤ (u j : ℝ) := by exact_mod_cast (show 1 ≤ u j by omega)
      exact mul_le_mul_of_nonneg_right ((hc j).2.trans hpl) (by linarith)
  · simp [h i j hij]

theorem box_iff (G : ι → ι → ℝ) (hpos : ∀ i, 0 ≤ G i i) :
    boxTest G ↔ ∀ i j, i ≠ j → G i j = 0 :=
  ⟨box_requires_diagonal G, fun h => diagonal_suffices G h hpos⟩

omit [DecidableEq ι] in
/-- Change in the sum of the two squared transport costs after exchanging endpoints. -/
theorem crossing (x y z v : ι → ℝ) :
    (∑ i, (x i - z i)^2) + (∑ i, (y i - v i)^2) -
    ((∑ i, (x i - v i)^2) + (∑ i, (y i - z i)^2)) =
    2 * ∑ i, (x i - y i) * (v i - z i) := by
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
/-- Two points in a common contracted fiber have a strictly improvable cost
unless they agree. This identity is before the Gaussian approximation error. -/
theorem contracted (x y u v : ι → ℝ) (r : ℝ)
    (h : ∀ i, x i + r * u i = y i + r * v i) :
    r * (∑ i, (x i - y i) * ((y i + v i) - (x i + u i))) =
      (1-r) * (∑ i, (x i - y i)^2) := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : r * ((y i + v i) - (x i + u i)) = (1-r)*(x i - y i) := by
    linarith only [h i]
  rw [mul_left_comm, hi]
  ring

/-- The gap to the general leading bound has three nonnegative components. -/
theorem array_gap (p a b h : ℝ) :
    p/3 - ((p+a+2*b)/12 + h/18) =
      (3*(p-a)+4*(p-b)+2*(p-b-h))/36 := by ring

/-- In the identical case the two sources of algebraic deficit are explicit. -/
theorem identical_gap (d p h : ℝ) (hd : 0 < d) :
    (5*d+7)/(36*d)*p - ((d+3)/(12*(d+1))*(p+d)+h/18) =
      (d+7)/(36*d*(d+1))*(p-d^2)+(p-d-h)/18 := by
  have hd' : d ≠ 0 := hd.ne'
  have he : d+1 ≠ 0 := by linarith
  field_simp
  ring

end FourthGeometry

#print axioms FourthGeometry.pair_sum
#print axioms FourthGeometry.projection
#print axioms FourthGeometry.pair_identity
#print axioms FourthGeometry.cubic_identity
#print axioms FourthGeometry.second_moment
#print axioms FourthGeometry.radial_identity
#print axioms FourthGeometry.cubic_budget
#print axioms FourthGeometry.equality_rel
#print axioms FourthGeometry.permute
#print axioms FourthGeometry.simplex_pair
#print axioms FourthGeometry.extremal_support
#print axioms FourthGeometry.box_requires_diagonal
#print axioms FourthGeometry.diagonal_suffices
#print axioms FourthGeometry.box_iff
#print axioms FourthGeometry.crossing
#print axioms FourthGeometry.contracted
#print axioms FourthGeometry.array_gap
#print axioms FourthGeometry.identical_gap
