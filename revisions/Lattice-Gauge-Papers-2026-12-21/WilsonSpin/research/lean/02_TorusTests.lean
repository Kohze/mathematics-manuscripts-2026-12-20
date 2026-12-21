import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
open Real

namespace Torus
noncomputable section
def Step2 (v x y : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r ≤ v*x*(1+r) ∧
    2*r - 3*r^2 ≤ v*x ∧ v*(y-x) ≤ r^2

def Step3 (v x y : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ 2*r ≤ v*x*(1+r) ∧
    3*r - 3*r^2 - r^3 ≤ v*x ∧ v*(y-x) ≤ r^3

def c : ℝ := 1.062 / 16
def a : ℝ := (0.54*c)^2
def b : ℝ := (0.38*c)^3 / 50

lemma two {v d x y : ℝ} (hv : 0 < v) (hV : v ≤ 54)
    (hd : d ≤ 1/50) (hx : x ≤ c*d) (h : Step2 v x y) :
    y ≤ x + a*v*d^2 := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  have H := mul_le_mul_of_nonneg_left hx hv.le
  have ht : v*x ≤ 0.072 := by
    unfold c at H
    nlinarith [mul_le_mul_of_nonneg_left hd hv.le]
  have hr1 : r ≤ 0.08 := by nlinarith
  have hr2 : r ≤ 0.042 := by nlinarith
  have hr3 : r ≤ 0.54*c*v*d := by nlinarith
  have hr4 := pow_le_pow_left₀ hr hr3 2
  apply le_of_mul_le_mul_left _ hv
  unfold a
  linarith only [h3, hr4]

lemma three {v d x y : ℝ} (hv : 0 < v) (hV : v ≤ 192)
    (hd : d ≤ 1/50) (hx : x ≤ c*d) (h : Step3 v x y) :
    y ≤ x + b*v^2*d^2 := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  have H := mul_le_mul_of_nonneg_left hx hv.le
  have ht : v*x ≤ 0.255 := by
    unfold c at H
    nlinarith [mul_le_mul_of_nonneg_left hd hv.le]
  have hr1 : r ≤ 0.15 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hr1 (sq_nonneg r)
  have hr2 : r ≤ 0.11 := by nlinarith
  have hr3 : r ≤ 0.38*c*v*d := by nlinarith
  have hr4 := pow_le_pow_left₀ hr hr3 3
  have hd3 := mul_le_mul_of_nonneg_left hd (sq_nonneg d)
  have hc : 0 < c := by unfold c; norm_num
  have hd4 := mul_le_mul_of_nonneg_left hd3
    (show 0 ≤ (0.38*c*v)^3 by positivity)
  apply le_of_mul_le_mul_left _ hv
  unfold b
  linarith only [h3, hr4, hd4]

-- The three bounds from the directional trace, in logarithmic form.
def TraceStep (n v x y : ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ (n-1)*log (1+r) ≤ v*x ∧
    n*log (1+r) - log (1+r^(if n=2 then 2 else 3 : ℕ)) ≤ v*x ∧
    v*(y-x) ≤ log (1+r^(if n=2 then 2 else 3 : ℕ))

lemma logaux {r : ℝ} (hr : 0 ≤ r) :
    r ≤ (1+r)*log (1+r) ∧ r-r^2 ≤ log (1+r) := by
  have hp : 0 < 1+r := by linarith
  have lo := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hp.le
  have K : r ≤ (1+r)*log (1+r) := by
    rw [mul_sub, mul_inv_cancel₀ hp.ne'] at lo
    linarith
  constructor
  · exact K
  · apply le_of_mul_le_mul_left _ hp
    linarith [pow_nonneg hr 3]

lemma get2 {v x y : ℝ} (s : TraceStep 2 v x y) : Step2 v x y := by
  obtain ⟨r, hr, h1, h2, h3⟩ := s
  norm_num at h1 h2 h3
  obtain ⟨l1,l2⟩ := logaux hr
  have u := log_le_sub_one_of_pos (show 0 < 1+r^2 by positivity)
  exact ⟨r, hr, by nlinarith, by linarith, by linarith⟩

lemma get3 {v x y : ℝ} (s : TraceStep 3 v x y) : Step3 v x y := by
  obtain ⟨r, hr, h1, h2, h3⟩ := s
  norm_num at h1 h2 h3
  obtain ⟨l1,l2⟩ := logaux hr
  have u := log_le_sub_one_of_pos (show 0 < 1+r^3 by positivity)
  exact ⟨r, hr, by nlinarith, by linarith, by linarith⟩

theorem contraction {d x0 x1 x2 x3 x4 x5 x6 x7 x8 : ℝ}
    (hd : d ≤ 1/50) (h0 : x0 = d/16)
    (s1 : Step2 16 x0 x1) (s2 : Step2 24 x1 x2)
    (s3 : Step2 36 x2 x3) (s4 : Step2 54 x3 x4)
    (s5 : Step3 81 x4 x5) (s6 : Step3 108 x5 x6)
    (s7 : Step3 144 x6 x7) (s8 : Step3 192 x7 x8) :
    256*(x8-x0) ≤ 49*d^2 := by
  have hd0 : 0 ≤ d := by
    obtain ⟨r, hr, h1, _, _⟩ := s1
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos (show x0 < 0 by linarith)
      (show 0 < 1+r by linarith)]
  have step : d/16 + 49/256*d^2 ≤ c*d := by
    unfold c
    nlinarith
  have left : 0 ≤ a*d^2 := by unfold a; positivity
  have right : 0 ≤ b*d^2 := by unfold b c; positivity
  have total : (130*a + 75825*b)*d^2 ≤ 49/256*d^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
    unfold a b c
    norm_num
  have h1 := two (by norm_num) (by norm_num) hd
    (by linarith only [h0, step, sq_nonneg d]) s1
  have h2 := two (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,step,total,left,right]) s2
  have h3 := two (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,step,total,left,right]) s3
  have h4 := two (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,h3,step,total,left,right]) s4
  have h5 := three (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,h3,h4,step,total,left,right]) s5
  have h6 := three (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,h3,h4,h5,step,total,left,right]) s6
  have h7 := three (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,h3,h4,h5,h6,step,total,left,right]) s7
  have h8 := three (by norm_num) (by norm_num) hd
    (by linarith only [h0,h1,h2,h3,h4,h5,h6,h7,step,total,left,right]) s8
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,total]
#print axioms contraction

def Bridge (d e : ℝ) : Prop :=
  ∃ x1 x2 x3 x4 x5 x6 x7 x8 : ℝ,
    TraceStep 2 16 (d/16) x1 ∧ TraceStep 2 24 x1 x2 ∧
    TraceStep 2 36 x2 x3 ∧ TraceStep 2 54 x3 x4 ∧
    TraceStep 3 81 x4 x5 ∧ TraceStep 3 108 x5 x6 ∧
    TraceStep 3 144 x6 x7 ∧ TraceStep 3 192 x7 x8 ∧
    e = 256*(x8-d/16)

theorem decay (D : ℕ → ℝ) (nn : ∀ i, 0 ≤ D i)
    (seed : D 0 ≤ 1/50) (steps : ∀ i, Bridge (D i) (D (i+1)))
    (i : ℕ) : 49*D i ≤ (49/50 : ℝ)^(2^i) := by
  induction i with
  | zero => norm_num; linarith
  | succ k ih =>
    have sm : D k ≤ 1/50 := by
      have u : (49/50 : ℝ)^(2^k) ≤ 49/50 := by
        apply pow_le_of_le_one (by norm_num) (by norm_num)
        positivity
      linarith
    obtain ⟨_,_,_,_,_,_,_,_,s1,s2,s3,s4,s5,s6,s7,s8,he⟩ := steps k
    have H := contraction sm rfl (get2 s1) (get2 s2) (get2 s3) (get2 s4)
      (get3 s5) (get3 s6) (get3 s7) (get3 s8)
    rw [pow_succ, pow_mul]
    have K := pow_le_pow_left₀ (show 0 ≤ 49*D k by linarith [nn k]) ih 2
    linarith
#print axioms decay
end
end Torus

namespace Torus
noncomputable section

-- z n is the log of a positive trace. g is log of the top eigenvalue.
-- Excited ratios include any additional copies of the top eigenvalue.
structure Spectrum (z : ℕ → ℝ) where
  g : ℝ
  r : ℕ → ℝ
  s : ℕ → ℝ
  lo : ∀ i, 0 ≤ r i
  hi : ∀ i, r i ≤ 1
  sums : ∀ n : ℕ, 0 < n → HasSum (fun i => (r i)^n) (s n)
  trace : ∀ n : ℕ, 0 < n → z n = (n:ℝ)*g + log (1+s n)

variable {z : ℕ → ℝ}

def Spectrum.block (p : Spectrum z) {k : ℕ} (hk : 0 < k) :
    Spectrum (fun n => z (k*n)) where
  g := k*p.g
  r i := (p.r i)^k
  s n := p.s (k*n)
  lo i := pow_nonneg (p.lo i) k
  hi i := (pow_le_of_le_one (p.lo i) (p.hi i) hk.ne').trans (p.hi i)
  sums n hn := by simpa only [pow_mul] using p.sums (k*n) (Nat.mul_pos hk hn)
  trace n hn := by
    rw [p.trace (k*n) (Nat.mul_pos hk hn), Nat.cast_mul]
    ring

lemma Spectrum.pos (p : Spectrum z) {n : ℕ} (hn : 0 < n) :
    0 ≤ p.s n :=
  HasSum.nonneg (fun i => pow_nonneg (p.lo i) n) (p.sums n hn)

lemma Spectrum.small (p : Spectrum z) {n : ℕ} (hn : 0 < n) :
    log (1+p.s n) ≤ log (1+p.s 1) := by
  have H := p.pos hn
  apply log_le_log (by linarith)
  apply add_le_add_right
  apply hasSum_le _ (p.sums n hn) (p.sums 1 (by decide))
  intro i
  rw [pow_one]
  exact pow_le_of_le_one (p.lo i) (p.hi i) hn.ne'

lemma Spectrum.envelope (p : Spectrum z) {n : ℕ} (hn : 0 < n) :
    z n ≤ n*z 1 := by
  rw [p.trace n hn, p.trace 1 (by decide), Nat.cast_one, one_mul]
  have hs := p.pos (n:=1) (by decide)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := log_nonneg (show 1 ≤ 1 + p.s 1 by linarith)
  nlinarith [p.small hn]

lemma Spectrum.tail (p : Spectrum z) {n : ℕ} (hn : 0 < n) :
    log (1+p.s n) ≤ log (1+(p.s 1)^n) := by
  have H := p.pos hn
  apply log_le_log (by linarith)
  apply add_le_add_right
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  apply hasSum_le _ (p.sums _ hn) ((p.sums 1 (by decide)).mul_left _)
  intro i
  have hm := le_hasSum (p.sums 1 (by decide)) i (fun j _ => pow_nonneg (p.lo j) _)
  simp only [pow_one] at hm ⊢
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.lo i) hm m) (p.lo i)

lemma Spectrum.grow2 (p : Spectrum z) {v x y u : ℝ}
    (h : z 1 ≤ u) (hx : v*x = 2*u-z 2)
    (hy : 3*v*y = 2*(3*u-z 3)) : TraceStep 2 v x y := by
  refine ⟨p.s 1, p.pos (by decide), ?_⟩
  rw [p.trace 1 (by decide)] at h
  rw [p.trace 2 (by decide)] at hx
  rw [p.trace 3 (by decide)] at hy
  have hu := p.pos (n:=3) (by decide)
  have hl := log_nonneg (show 1 ≤ 1 + p.s 3 by linarith)
  have a2 := p.small (n:=2) (by decide)
  have b2 := p.tail (n:=2) (by decide)
  norm_num at h hx hy ⊢
  constructor
  · linarith
  constructor <;> linarith

lemma Spectrum.grow3 (p : Spectrum z) {v x y u : ℝ}
    (h : z 1 ≤ u) (hx : v*x = 3*u-z 3)
    (hy : 4*v*y = 3*(4*u-z 4)) : TraceStep 3 v x y := by
  refine ⟨p.s 1, p.pos (by decide), ?_⟩
  rw [p.trace 1 (by decide)] at h
  rw [p.trace 3 (by decide)] at hx
  rw [p.trace 4 (by decide)] at hy
  have hu := p.pos (n:=4) (by decide)
  have hl := log_nonneg (show 1 ≤ 1 + p.s 4 by linarith)
  have a3 := p.small (n:=3) (by decide)
  have b3 := p.tail (n:=3) (by decide)
  norm_num at h hx hy ⊢
  constructor
  · linarith
  constructor <;> linarith


abbrev Boxes := ℕ → ℕ → ℕ → ℕ → ℝ
structure Grid (Z : Boxes) where
  x : ∀ b c d, 0 < b → 0 < c → 0 < d → Spectrum (fun i => Z i b c d)
  y : ∀ a c d, 0 < a → 0 < c → 0 < d → Spectrum (fun i => Z a i c d)
  z : ∀ a b d, 0 < a → 0 < b → 0 < d → Spectrum (fun i => Z a b i d)
  t : ∀ a b c, 0 < a → 0 < b → 0 < c → Spectrum (fun i => Z a b c i)

variable {Z : Boxes}
def cube (Z : Boxes) (n : ℕ) := Z n n n n
def defect (Z : Boxes) (n : ℕ) := 16*cube Z n - cube Z (n*2)
def scaled (Z : Boxes) (n : ℕ) : Boxes :=
  fun i j k l => Z (n*i) (n*j) (n*k) (n*l)

def Grid.block (p : Grid Z) {n : ℕ} (hn : 0 < n) : Grid (scaled Z n) where
  x _i _j _k hi hj hk := (p.x _ _ _ (Nat.mul_pos hn hi) (Nat.mul_pos hn hj) (Nat.mul_pos hn hk)).block hn
  y _i _j _k hi hj hk := (p.y _ _ _ (Nat.mul_pos hn hi) (Nat.mul_pos hn hj) (Nat.mul_pos hn hk)).block hn
  z _i _j _k hi hj hk := (p.z _ _ _ (Nat.mul_pos hn hi) (Nat.mul_pos hn hj) (Nat.mul_pos hn hk)).block hn
  t _i _j _k hi hj hk := (p.t _ _ _ (Nat.mul_pos hn hi) (Nat.mul_pos hn hj) (Nat.mul_pos hn hk)).block hn

lemma Grid.upper (p : Grid Z) (i j k l : ℕ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    Z i j k l ≤ (i:ℝ)*(j:ℝ)*(k:ℝ)*(l:ℝ)*Z 1 1 1 1 := by
  calc
    _ ≤ (i:ℝ)*Z 1 j k l := (p.x _ _ _ hj hk hl).envelope hi
    _ ≤ (i:ℝ)*((j:ℝ)*Z 1 1 k l) :=
      mul_le_mul_of_nonneg_left ((p.y _ _ _ (by decide) hk hl).envelope hj) (by positivity)
    _ ≤ (i:ℝ)*((j:ℝ)*((k:ℝ)*Z 1 1 1 l)) := by
      gcongr
      exact (p.z 1 1 l (by decide) (by decide) hl).envelope hk
    _ ≤ (i:ℝ)*((j:ℝ)*((k:ℝ)*((l:ℝ)*Z 1 1 1 1))) := by
      gcongr
      exact (p.t 1 1 1 (by decide) (by decide) (by decide)).envelope hl
    _ = _ := by ring

lemma Grid.nn (p : Grid Z) {n : ℕ} (hn : 0 < n) : 0 ≤ defect Z n := by
  have H := (p.block hn).upper 2 2 2 2 (by decide) (by decide) (by decide) (by decide)
  norm_num [scaled] at H
  unfold defect cube
  linarith

set_option maxHeartbeats 1500000 in
lemma Grid.one (p : Grid Z) : Bridge (defect Z 1) (defect Z 2) := by
  norm_num [defect, cube]
  unfold Bridge
  refine ⟨(Z 1 1 1 1 - Z 3 2 2 2/24),
    (Z 1 1 1 1 - Z 3 3 2 2/36),
    (Z 1 1 1 1 - Z 3 3 3 2/54),
    (Z 1 1 1 1 - Z 3 3 3 3/81),
    (Z 1 1 1 1 - Z 4 3 3 3/108),
    (Z 1 1 1 1 - Z 4 4 3 3/144),
    (Z 1 1 1 1 - Z 4 4 4 3/192),
    (Z 1 1 1 1 - Z 4 4 4 4/256),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have H := p.upper 1 2 2 2 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.x 2 2 2 (by decide) (by decide) (by decide)).grow2 (u := 8*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 3 1 2 2 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.y 3 2 2 (by decide) (by decide) (by decide)).grow2 (u := 12*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 3 3 1 2 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.z 3 3 2 (by decide) (by decide) (by decide)).grow2 (u := 18*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 3 3 3 1 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.t 3 3 3 (by decide) (by decide) (by decide)).grow2 (u := 27*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 1 3 3 3 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.x 3 3 3 (by decide) (by decide) (by decide)).grow3 (u := 27*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 4 1 3 3 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.y 4 3 3 (by decide) (by decide) (by decide)).grow3 (u := 36*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 4 4 1 3 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.z 4 4 3 (by decide) (by decide) (by decide)).grow3 (u := 48*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · have H := p.upper 4 4 4 1 (by decide) (by decide) (by decide) (by decide)
    norm_num at H
    apply (p.t 4 4 4 (by decide) (by decide) (by decide)).grow3 (u := 64*Z 1 1 1 1)
    · linarith
    · ring
    · ring
  · ring

lemma Grid.transition (p : Grid Z) {n : ℕ} (hn : 0 < n) :
    Bridge (defect Z n) (defect Z (n*2)) := by
  simpa only [defect, cube, scaled, Nat.mul_one, Nat.mul_assoc] using (p.block hn).one

theorem Grid.iterate (p : Grid Z) {L : ℕ} (hL : 0 < L)
    (seed : defect Z L ≤ 1/50) (i : ℕ) :
    49 * defect Z (L*2^i) ≤ (49/50 : ℝ)^(2^i) := by
  apply decay (fun j => defect Z (L*2^j)) _ _ _ i
  · intro j
    exact p.nn (by positivity)
  · simpa using seed
  · intro j
    rw [pow_succ, ← Nat.mul_assoc]
    exact p.transition (by positivity)
#print axioms Grid.iterate


lemma Spectrum.prices (p : Spectrum z) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    log (1+p.s n) ≤ log (1+p.s m) := by
  have hn := lt_of_lt_of_le hm hmn
  have hs := p.pos hn
  apply log_le_log (by linarith)
  apply add_le_add_right
  exact hasSum_le (fun i => pow_le_pow_of_le_one (p.lo i) (p.hi i) hmn)
    (p.sums n hn) (p.sums m hm)

lemma Spectrum.compare (p : Spectrum z) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (m:ℝ)*z n ≤ (n:ℝ)*z m := by
  have hn := lt_of_lt_of_le hm hmn
  rw [p.trace m hm, p.trace n hn]
  have hs := p.pos hm
  have hs' := log_nonneg (show 1 ≤ 1 + p.s m by linarith)
  have he : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
  have H := mul_le_mul_of_nonneg_left (p.prices hm hmn) (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith [mul_le_mul_of_nonneg_right he hs']

lemma Grid.density (p : Grid Z) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (m:ℝ)^4*cube Z n ≤ (n:ℝ)^4*cube Z m := by
  have hn := lt_of_lt_of_le hm hmn
  have A := (p.x n n n hn hn hn).compare hm hmn
  have B := (p.y m n n hm hn hn).compare hm hmn
  have C := (p.z m m n hm hm hn).compare hm hmn
  have D := (p.t m m m hm hm hm).compare hm hmn
  have A' := mul_le_mul_of_nonneg_left A (show 0 ≤ (m:ℝ)^3 by positivity)
  have B' := mul_le_mul_of_nonneg_left B (show 0 ≤ (m:ℝ)^2*n by positivity)
  have C' := mul_le_mul_of_nonneg_left C (show 0 ≤ (m:ℝ)*n^2 by positivity)
  have D' := mul_le_mul_of_nonneg_left D (show 0 ≤ (n:ℝ)^3 by positivity)
  unfold cube
  linarith only [A', B', C', D']

lemma Grid.interpolate (p : Grid Z) {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (hnm : n ≤ m*2) :
    defect Z n ≤ 16*defect Z m + defect Z (m*2) := by
  have hn := lt_of_lt_of_le hm hmn
  have A := p.density hm hmn
  have B := p.density (m:=n*2) (n:=m*2*2) (by positivity) (by omega)
  push_cast at B
  have C : (n:ℝ)^4 ≤ ((m:ℝ)*2)^4 := by
    gcongr
    exact_mod_cast hnm
  have D := mul_le_mul_of_nonneg_right C
    (show 0 ≤ 16*defect Z m + defect Z (m*2) by
      have := p.nn hm
      have := p.nn (n:=m*2) (by positivity)
      positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^4 by positivity)
  unfold defect at D ⊢
  linarith only [A,B,D]

lemma Grid.spectral (p : Grid Z) {n : ℕ} (hn : 0 < n)
    (w : Spectrum (fun i => Z n n n i)) :
    8*log (1+w.s n) ≤ defect Z n := by
  have ht := Nat.mul_pos hn (show 0 < 2 by decide)
  have A := (p.x n n (n*2) hn hn ht).compare hn (show n ≤ n*2 by omega)
  have B := (p.y (n*2) n (n*2) ht hn ht).compare hn (show n ≤ n*2 by omega)
  have C := (p.z (n*2) (n*2) (n*2) ht ht ht).compare hn (show n ≤ n*2 by omega)
  have D : Z n n n (n*2) ≤ 2*Z n n n n - log (1+w.s n) := by
    have H := w.trace _ ht
    have K := w.trace _ hn
    push_cast at H
    linarith only [H,K,w.prices hn (show n ≤ n*2 by omega)]
  push_cast at A B C
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  unfold defect cube
  linarith only [A,B,C,mul_le_mul_of_nonneg_left D (Nat.cast_nonneg (α:=ℝ) n)]


lemma Grid.within (p : Grid Z) {L n j : ℕ} (hL : 0 < L)
    (seed : defect Z L ≤ 1/50)
    (hb : L*2^j ≤ n) (he : n ≤ L*2^j*2)
    (w : Spectrum (fun i => Z n n n i)) :
    w.s n ≤ (49/50 : ℝ)^(2^j) := by
  have hn := lt_of_lt_of_le (show 0 < L*2^j by positivity) hb
  have A := p.iterate hL seed j
  have B := p.iterate hL seed (j+1)
  have C := p.interpolate (by positivity) hb he
  rw [pow_succ 2 j, ← Nat.mul_assoc] at B
  have W := pow_le_pow_of_le_one (show (0:ℝ) ≤ 49/50 by norm_num)
    (show (49:ℝ)/50 ≤ 1 by norm_num) (show (2:ℕ)^j ≤ 2^j*2 by omega)
  have F := p.spectral hn w
  have D : 392*log (1+w.s n) ≤ 17*(49/50 : ℝ)^(2^j) := by
    linarith only [A,B,C,W,F]
  have U : (49/50 : ℝ)^(2^j) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have H := w.pos hn
  have E := (logaux H).1
  have G : log (1+w.s n) ≤ 17/392 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left G H]

theorem Grid.gap (p : Grid Z) {L n : ℕ} (hL : 0 < L)
    (seed : defect Z L ≤ 1/50) (hl : L ≤ n)
    (w : Spectrum (fun i => Z n n n i)) (i : ℕ) :
    (w.r i)^(2*L) ≤ (49:ℝ)/50 := by
  have hn := lt_of_lt_of_le hL hl
  obtain ⟨j, hlo, hhi⟩ := exists_nat_pow_near
    (show 1 ≤ n/L from (Nat.le_div_iff_mul_le hL).mpr (by simpa using hl))
    (show 1 < (2:ℕ) by decide)
  have hb : L*2^j ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hL).mp hlo
  have he : n ≤ L*2^j*2 := by
    have H := (Nat.div_lt_iff_lt_mul hL).mp hhi
    rw [pow_succ] at H
    exact le_of_lt (by convert H using 1; ring)
  have F := p.within hL seed hb he w
  have G := le_hasSum (w.sums n hn) i (fun k _ => pow_nonneg (w.lo k) n)
  apply le_of_pow_le_pow_left₀ (n:=2^j) (by positivity) (by norm_num)
  rw [← pow_mul]
  have J : n ≤ 2*L*2^j := by convert he using 1; ring
  exact (pow_le_pow_of_le_one (w.lo i) (w.hi i) J).trans (G.trans F)

theorem Grid.energy (p : Grid Z) {L n : ℕ} (hL : 0 < L)
    (seed : defect Z L ≤ 1/50) (hl : L ≤ n)
    (w : Spectrum (fun i => Z n n n i)) (i : ℕ) (hi : 0 < w.r i)
    {spacing B : ℝ} (ha : 0 < spacing) (phys : (L:ℝ)*spacing ≤ B) :
    log (50/49) / (2*B) ≤ -log (w.r i) / spacing := by
  have lpos : 0 < (L:ℝ) := by exact_mod_cast hL
  have bpos := lt_of_lt_of_le (mul_pos lpos ha) phys
  have H := log_le_log (by positivity) (p.gap hL seed hl w i)
  rw [log_pow, show (49:ℝ)/50 = (50/49:ℝ)⁻¹ by norm_num, log_inv] at H
  push_cast at H
  have S : log (w.r i) ≤ 0 := log_nonpos hi.le (w.hi i)
  apply (div_le_div_iff₀ (by positivity) ha).mpr
  linarith only [mul_le_mul_of_nonneg_right H ha.le,
    mul_le_mul_of_nonneg_right phys (neg_nonneg.mpr S)]
#print axioms Grid.gap
#print axioms Grid.energy
end
end Torus


namespace Torus
noncomputable section

-- A and B have nonnegative coefficients and converge at t.
-- A is the padded partition function on sixteen copies of the smaller box.
-- B is the padded partition function on the enlarged box.
lemma shifted {A B : ℕ → ℝ} {a b t : ℝ} {k : ℕ}
    (sa : HasSum (fun j => A j*t^j) a)
    (sb : HasSum (fun j => B j*t^j) b)
    (ht : 0 ≤ t) (low : ∀ j < k, A j = B j)
    (diff : ∀ j, A (j+k) - B (j+k) ≤ 32*A j) :
    a-b ≤ 32*t^k*a := by
  let f (j : ℕ) := A j*t^j - B j*t^j
  have E : ∑ j ∈ Finset.range k, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    unfold f
    rw [low j (Finset.mem_range.mp hj), sub_self]
  have F : HasSum (fun j => f (j+k)) (a-b) := by
    rw [hasSum_nat_add_iff, E, add_zero]
    exact sa.sub sb
  apply hasSum_le _ F (sa.mul_left (32*t^k))
  intro j
  unfold f
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right (diff j)
    (show 0 ≤ t^j*t^k by positivity)]

lemma tail_bound {A : ℕ → ℝ} {J : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (step : ∀ j, J ≤ j → A (j+1) ≤ u*A j)
    (j : ℕ) (hj : J ≤ j) (k : ℕ) :
    A (j+k) ≤ u^k*A j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ']
    exact (step _ (by omega)).trans (by rw [mul_assoc]; gcongr)

lemma finite_test {A B : ℕ → ℝ} {a b t u : ℝ} {k J : ℕ}
    (sa : HasSum (fun j => A j*t^j) a)
    (sb : HasSum (fun j => B j*t^j) b)
    (hp : 0 < a) (pos : 0 < b) (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j)
    (ht : 0 ≤ t) (htk : t^k ≤ 1/4096)
    (hu : 0 ≤ u) (huk : u^k ≤ 32)
    (step : ∀ j, J ≤ j → A (j+1) ≤ u*A j)
    (low : ∀ j < k, A j = B j)
    (middle : ∀ j < J, A (j+k) - B (j+k) ≤ 32*A j) :
    log a - log b ≤ 1/50 := by
  have hA := HasSum.nonneg (fun i => mul_nonneg (ha i) (pow_nonneg ht i)) sa
  have diff : ∀ j, A (j+k) - B (j+k) ≤ 32*A j := by
    intro j
    by_cases hj : j < J
    · exact middle j hj
    have H := tail_bound hu step j (le_of_not_gt hj) k
    linarith only [H,hb (j+k),mul_le_mul_of_nonneg_right huk (ha j)]
  have H := shifted sa sb ht low diff
  rw [← log_div hp.ne' pos.ne']
  have U : a/b ≤ 1+1/50 := by
    apply (div_le_iff₀ pos).mpr
    linarith only [H,mul_le_mul_of_nonneg_right htk hA,hA]
  linarith [log_le_sub_one_of_pos (div_pos hp pos)]


lemma chart {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hk : (n:ℝ)*(1-t) ≥ 3) : t^(4*n) ≤ 1/4096 := by
  have H : t ≤ exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have K : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ exp (t-1)^(4*n) := pow_le_pow_left₀ ht H _
    _ = exp (((4*n:ℕ):ℝ)*(t-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp (-12) := by apply Real.exp_le_exp.mpr; push_cast; linarith
    _ = (exp 1 ^ 12)⁻¹ := by
      rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    _ ≤ 1/4096 := by
      rw [one_div]
      apply (inv_le_inv₀ (by positivity) (by norm_num)).mpr
      exact le_trans (by norm_num : (4096:ℝ) ≤ 2^12) (pow_le_pow_left₀ (by norm_num) K 12)

lemma ratio {k : ℕ} {u : ℝ} (hu : 0 ≤ u) (hk : (k:ℝ)*(u-1) ≤ 1) :
    u^k ≤ 32 := by
  have H : u ≤ exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
  have K : exp (1/2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num at h
    linarith
  calc
    _ ≤ exp (u-1)^k := pow_le_pow_left₀ hu H _
    _ = exp ((k:ℝ)*(u-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp 1 := Real.exp_le_exp.mpr hk
    _ = exp (1/2) * exp (1/2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 32 := by nlinarith [exp_pos (1/2)]


lemma ratio_step {A : ℕ → ℝ} {M u : ℝ} {J : ℕ}
    (hu : 1 ≤ u) (cut : M ≤ J*(u-1))
    (ha : ∀ j, 0 ≤ A j)
    (recurrence : ∀ j : ℕ, (j+1:ℝ)*A (j+1) ≤ (j+1+M:ℝ)*A j)
    (j : ℕ) (hj : J ≤ j) : A (j+1) ≤ u*A j := by
  have K : (J:ℝ) ≤ j+1 := by exact_mod_cast (show J ≤ j+1 by omega)
  have H : (j:ℝ)+1+M ≤ (j+1:ℝ)*u := by
    nlinarith [mul_le_mul_of_nonneg_right K (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j+1 by positivity)
  linarith only [recurrence j,mul_le_mul_of_nonneg_right H (ha j)]

theorem Grid.from_coefficients {Z : Boxes} (p : Grid Z)
    {A B : ℕ → ℝ} {a b t u M spacing bound : ℝ} {L J n : ℕ}
    (sa : HasSum (fun j => A j*t^j) a)
    (sb : HasSum (fun j => B j*t^j) b)
    (hp : 0 < a) (pos : 0 < b) (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j)
    (idn : defect Z L = log a - log b)
    (ht : 0 ≤ t) (hk : (L:ℝ)*(1-t) ≥ 3)
    (hu : 1 ≤ u) (huk : ((4*L:ℕ):ℝ)*(u-1) ≤ 1) (cut : M ≤ J*(u-1))
    (recurrence : ∀ j : ℕ, (j+1:ℝ)*A (j+1) ≤ (j+1+M:ℝ)*A j)
    (low : ∀ j < 4*L, A j = B j)
    (middle : ∀ j < J, A (j+4*L) - B (j+4*L) ≤ 32*A j)
    (hL : 0 < L) (hl : L ≤ n)
    (w : Spectrum (fun i => Z n n n i)) (i : ℕ) (hi : 0 < w.r i)
    (hs : 0 < spacing) (phys : (L:ℝ)*spacing ≤ bound) :
    log (50/49) / (2*bound) ≤ -log (w.r i) / spacing := by
  have H := le_trans zero_le_one hu
  have seed := finite_test sa sb hp pos ha hb ht (chart ht hk)
    H (ratio H huk) (ratio_step hu cut ha recurrence) low middle
  exact p.energy hL (idn.symm ▸ seed) hl w i hi hs phys
#print axioms Grid.from_coefficients
end
end Torus


namespace Torus
noncomputable section

-- M,N are the Haar moments of the two models.
-- q j = lambda^j / j!, so the tests at shifted arguments use the same moments.
theorem window {M N q : ℕ → ℝ} {a b low high l h u : ℝ}
    (sa : HasSum (fun j => q j*M j) a)
    (sb : HasSum (fun j => q j*N j) b)
    (sl : HasSum (fun j : ℕ => exp (u*(l-j))* (q j*M j)) low)
    (sh : HasSum (fun j : ℕ => exp (u*(j-h))* (q j*M j)) high)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (hm : ∀ j, 0 ≤ M j) (hn : ∀ j, 0 ≤ N j) (hq : ∀ j, 0 ≤ q j)
    (tails : low + high ≤ a/128)
    (test : ∀ j : ℕ, l ≤ j → (j:ℝ) ≤ h → 128*N j ≥ 127*M j) :
    log a - log b ≤ 1/50 := by
  have H : a-b ≤ (1/128)*a + (low+high) := by
    apply hasSum_le _ (sa.sub sb) ((sa.mul_left (1/128)).add (sl.add sh))
    intro j
    have A := mul_nonneg (hq j) (hm j)
    have B := mul_nonneg (hq j) (hn j)
    have L := mul_nonneg (exp_pos (u*(l-j))).le A
    have R := mul_nonneg (exp_pos (u*(j-h))).le A
    by_cases h1 : l ≤ (j:ℝ)
    · by_cases h2 : (j:ℝ) ≤ h
      · linarith only [L,R,mul_le_mul_of_nonneg_left (test j h1 h2) (hq j)]
      · have K := Real.one_le_exp_iff.mpr (mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge h2)))
        linarith only [A,B,L,mul_le_mul_of_nonneg_right K A]
    · have K := Real.one_le_exp_iff.mpr (mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge h1)))
      linarith only [A,B,R,mul_le_mul_of_nonneg_right K A]
  rw [← log_div ha.ne' hb.ne']
  have U : a/b ≤ 1+1/50 := by
    apply (div_le_iff₀ hb).mpr
    linarith only [H,tails,ha]
  linarith [log_le_sub_one_of_pos (div_pos ha hb)]

theorem Grid.from_window {Z : Boxes} (p : Grid Z)
    {M N q : ℕ → ℝ} {a b low high l h u spacing bound : ℝ} {L n : ℕ}
    (idn : defect Z L = log a - log b)
    (sa : HasSum (fun j => q j*M j) a)
    (sb : HasSum (fun j => q j*N j) b)
    (sl : HasSum (fun j : ℕ => exp (u*(l-j))* (q j*M j)) low)
    (sh : HasSum (fun j : ℕ => exp (u*(j-h))* (q j*M j)) high)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (hm : ∀ j, 0 ≤ M j) (hn : ∀ j, 0 ≤ N j) (hq : ∀ j, 0 ≤ q j)
    (tails : low + high ≤ a/128)
    (test : ∀ j : ℕ, l ≤ j → (j:ℝ) ≤ h → 128*N j ≥ 127*M j)
    (hL : 0 < L) (hl : L ≤ n)
    (w : Spectrum (fun i => Z n n n i)) (i : ℕ) (hi : 0 < w.r i)
    (hs : 0 < spacing) (phys : (L:ℝ)*spacing ≤ bound) :
    log (50/49) / (2*bound) ≤ -log (w.r i) / spacing := by
  have seed := window sa sb sl sh ha hb hu hm hn hq tails test
  exact p.energy hL (idn.symm ▸ seed) hl w i hi hs phys
#print axioms Grid.from_window
end
end Torus
