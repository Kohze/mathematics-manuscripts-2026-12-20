import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Facts used in Sections 4 and 15 of Transport Arrays. -/

namespace TransportAudit.Arrays
noncomputable section

/-- The interpolation exponent in Lemma 3 belongs to [0,1).
    The number of linear factors must be strictly less than the number of factors. -/
theorem interpolation (M j l : ℝ) (hj : 2 ≤ j) (hM : 2*j < M)
    (hl : 0 ≤ l) (hlt : l < j) :
    let θ := (M - 2*j + l)/(M-2)
    0 ≤ θ ∧ θ < 1 ∧ j - l/2 - θ = M/2 * (1-θ) := by
  dsimp only
  have hp : 0 < M - 2 := by linarith
  refine ⟨div_nonneg (by linarith) hp.le, (div_lt_one hp).2 (by linarith), ?_⟩
  field_simp
  ring

/-- Absorption after averaging the finite difference for Lemma 3. -/
theorem absorb (c u e r : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (he : e ≤ c/2)
    (h : c*u ≤ r + e*u) : u ≤ 2*r/c := by
  apply (le_div_iff₀ hc).2
  nlinarith [mul_le_mul_of_nonneg_right he hu]

def mon (i j : ℕ) (z : ℝ × ℝ) : ℝ := z.1 ^ i * z.2 ^ j

/-- Standard normal moment recursion. -/
def gm : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1 : ℝ) * gm n

def a (z : ℝ × ℝ) := z.1 ^ 2 - 1
def b (z : ℝ × ℝ) := z.2 ^ 2 - 1
def ψ (z : ℝ × ℝ) := (z.1 - z.2) * a z * b z
def u (z : ℝ × ℝ) := -a z * b z + (z.1-z.2)*a z*(2*z.2) - z.2 * ψ z
def v (z : ℝ × ℝ) := z.1 * ψ z - a z * b z - (z.1-z.2)*(2*z.1)*b z
def cost (t : ℝ) (z : ℝ × ℝ) :=
  ((a z/3 - t * u z)^2 + (b z/3 - t * v z)^2)^2

variable (L : (ℝ × ℝ → ℝ) →ₗ[ℝ] ℝ)
  (h : ∀ i j : ℕ, L (mon i j) = gm i * gm j)
include h

set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def c0 : ℝ × ℝ → ℝ :=
    ((((1 : ℝ) • mon 8 0 + (-4 : ℝ) • mon 6 0 +
    (2 : ℝ) • mon 4 4 + (-4 : ℝ) • mon 4 2) +
    (8 : ℝ) • mon 4 0 + (-4 : ℝ) • mon 2 4 + (8 : ℝ) • mon 2 2) +
    ((-8 : ℝ) • mon 2 0 + (1 : ℝ) • mon 0 8 + (-4 : ℝ) • mon 0 6 +
    (8 : ℝ) • mon 0 4 + (-8 : ℝ) • mon 0 2 + (4 : ℝ) • mon 0 0))

private theorem eval0 : L c0 = 128 := by
  unfold c0
  simp only [map_add, map_smul, h, smul_eq_mul]
  norm_num [gm]

-- divide coefficient 0 by 81
def c1 : ℝ × ℝ → ℝ :=
    (((((4 : ℝ) • mon 9 3 + (-12 : ℝ) • mon 9 1 + (-8 : ℝ) • mon 8 4 +
    (24 : ℝ) • mon 8 2 + (-8 : ℝ) • mon 8 0) +
    ((4 : ℝ) • mon 7 5 + (-24 : ℝ) • mon 7 3 + (52 : ℝ) • mon 7 1 +
    (40 : ℝ) • mon 6 4 + (-112 : ℝ) • mon 6 2)) +
    (((40 : ℝ) • mon 6 0 + (4 : ℝ) • mon 5 7 + (-40 : ℝ) • mon 5 5 +
    (92 : ℝ) • mon 5 3 + (-104 : ℝ) • mon 5 1) +
    ((-8 : ℝ) • mon 4 8 + (40 : ℝ) • mon 4 6 + (-128 : ℝ) • mon 4 4 +
    (216 : ℝ) • mon 4 2 + (-72 : ℝ) • mon 4 0))) +
    ((((4 : ℝ) • mon 3 9 + (-24 : ℝ) • mon 3 7 + (92 : ℝ) • mon 3 5 +
    (-144 : ℝ) • mon 3 3 + (104 : ℝ) • mon 3 1) +
    ((24 : ℝ) • mon 2 8 + (-112 : ℝ) • mon 2 6 + (216 : ℝ) • mon 2 4 +
    (-224 : ℝ) • mon 2 2 + (64 : ℝ) • mon 2 0)) +
    (((-12 : ℝ) • mon 1 9 + (52 : ℝ) • mon 1 7 + (-104 : ℝ) • mon 1 5 +
    (104 : ℝ) • mon 1 3 + (-48 : ℝ) • mon 1 1) +
    ((-8 : ℝ) • mon 0 8 + (40 : ℝ) • mon 0 6 + (-72 : ℝ) • mon 0 4 +
    (64 : ℝ) • mon 0 2 + (-16 : ℝ) • mon 0 0))))

private theorem eval1 : L c1 = -640 := by
  unfold c1
  simp only [map_add, map_smul, h, smul_eq_mul]
  norm_num [gm]

-- divide coefficient 1 by 27
def c2 : ℝ × ℝ → ℝ :=
    ((((((2 : ℝ) • mon 12 4 + (-4 : ℝ) • mon 12 2 + (2 : ℝ) • mon 12 0 +
    (-4 : ℝ) • mon 11 5 + (8 : ℝ) • mon 11 3) +
    ((-4 : ℝ) • mon 11 1 + (8 : ℝ) • mon 10 6 +
    (-60 : ℝ) • mon 10 4 + (96 : ℝ) • mon 10 2)) +
    (((-20 : ℝ) • mon 10 0 + (-20 : ℝ) • mon 9 7 + (160 : ℝ) • mon 9 5 +
    (-284 : ℝ) • mon 9 3 + (96 : ℝ) • mon 9 1) +
    ((28 : ℝ) • mon 8 8 + (-200 : ℝ) • mon 8 6 +
    (526 : ℝ) • mon 8 4 + (-516 : ℝ) • mon 8 2))) +
    ((((90 : ℝ) • mon 8 0 + (-20 : ℝ) • mon 7 9 + (192 : ℝ) • mon 7 7 +
    (-840 : ℝ) • mon 7 5 + (1280 : ℝ) • mon 7 3) +
    ((-420 : ℝ) • mon 7 1 + (8 : ℝ) • mon 6 10 +
    (-200 : ℝ) • mon 6 8 + (1032 : ℝ) • mon 6 6)) +
    (((-1960 : ℝ) • mon 6 4 + (1392 : ℝ) • mon 6 2 +
    (-224 : ℝ) • mon 6 0 + (-4 : ℝ) • mon 5 11) +
    ((160 : ℝ) • mon 5 9 + (-840 : ℝ) • mon 5 7 +
    (2096 : ℝ) • mon 5 5 + (-2436 : ℝ) • mon 5 3)))) +
    (((((736 : ℝ) • mon 5 1 + (2 : ℝ) • mon 4 12 + (-60 : ℝ) • mon 4 10 +
    (526 : ℝ) • mon 4 8 + (-1960 : ℝ) • mon 4 6) +
    ((3108 : ℝ) • mon 4 4 + (-1864 : ℝ) • mon 4 2 +
    (296 : ℝ) • mon 4 0 + (8 : ℝ) • mon 3 11)) +
    (((-284 : ℝ) • mon 3 9 + (1280 : ℝ) • mon 3 7 +
    (-2436 : ℝ) • mon 3 5 + (2224 : ℝ) • mon 3 3) +
    ((-600 : ℝ) • mon 3 1 + (-4 : ℝ) • mon 2 12 +
    (96 : ℝ) • mon 2 10 + (-516 : ℝ) • mon 2 8))) +
    ((((1392 : ℝ) • mon 2 6 + (-1864 : ℝ) • mon 2 4 + (968 : ℝ) • mon 2 2 +
    (-144 : ℝ) • mon 2 0 + (-4 : ℝ) • mon 1 11) +
    ((96 : ℝ) • mon 1 9 + (-420 : ℝ) • mon 1 7 +
    (736 : ℝ) • mon 1 5 + (-600 : ℝ) • mon 1 3)) +
    (((144 : ℝ) • mon 1 1 + (2 : ℝ) • mon 0 12 +
    (-20 : ℝ) • mon 0 10 + (90 : ℝ) • mon 0 8) +
    ((-224 : ℝ) • mon 0 6 + (296 : ℝ) • mon 0 4 +
    (-144 : ℝ) • mon 0 2 + (24 : ℝ) • mon 0 0)))))

private theorem eval2 : L c2 = 144128 := by
  unfold c2
  simp only [map_add, map_smul, h, smul_eq_mul]
  norm_num [gm]

-- divide coefficient 2 by 9
def c3 : ℝ × ℝ → ℝ :=
    ((((((4 : ℝ) • mon 13 7 + (-20 : ℝ) • mon 13 5 + (28 : ℝ) • mon 13 3 +
    (-12 : ℝ) • mon 13 1 + (-16 : ℝ) • mon 12 8 + (80 : ℝ) • mon 12 6) +
    ((-120 : ℝ) • mon 12 4 + (64 : ℝ) • mon 12 2 + (-8 : ℝ) • mon 12 0 +
    (28 : ℝ) • mon 11 9 + (-192 : ℝ) • mon 11 7 + (488 : ℝ) • mon 11 5)) +
    (((-496 : ℝ) • mon 11 3 + (140 : ℝ) • mon 11 1 + (-32 : ℝ) • mon 10 10 +
    (384 : ℝ) • mon 10 8 + (-1400 : ℝ) • mon 10 6 + (1864 : ℝ) • mon 10 4) +
    ((-808 : ℝ) • mon 10 2 + (88 : ℝ) • mon 10 0 + (28 : ℝ) • mon 9 11 +
    (-504 : ℝ) • mon 9 9 + (2244 : ℝ) • mon 9 7))) +
    ((((-4012 : ℝ) • mon 9 5 + (2960 : ℝ) • mon 9 3 + (-684 : ℝ) • mon 9 1 +
    (-16 : ℝ) • mon 8 12 + (384 : ℝ) • mon 8 10 + (-2480 : ℝ) • mon 8 8) +
    ((6824 : ℝ) • mon 8 6 + (-7952 : ℝ) • mon 8 4 + (3240 : ℝ) • mon 8 2 +
    (-352 : ℝ) • mon 8 0 + (4 : ℝ) • mon 7 13)) +
    (((-192 : ℝ) • mon 7 11 + (2244 : ℝ) • mon 7 9 + (-8448 : ℝ) • mon 7 7 +
    (13036 : ℝ) • mon 7 5 + (-8096 : ℝ) • mon 7 3 + (1644 : ℝ) • mon 7 1) +
    ((80 : ℝ) • mon 6 12 + (-1400 : ℝ) • mon 6 10 + (6824 : ℝ) • mon 6 8 +
    (-14848 : ℝ) • mon 6 6 + (14768 : ℝ) • mon 6 4)))) +
    (((((-5576 : ℝ) • mon 6 2 + (600 : ℝ) • mon 6 0 + (-20 : ℝ) • mon 5 13 +
    (488 : ℝ) • mon 5 11 + (-4012 : ℝ) • mon 5 9 + (13036 : ℝ) • mon 5 7) +
    ((-18296 : ℝ) • mon 5 5 + (10284 : ℝ) • mon 5 3 + (-1928 : ℝ) • mon 5 1 +
    (-120 : ℝ) • mon 4 12 + (1864 : ℝ) • mon 4 10)) +
    (((-7952 : ℝ) • mon 4 8 + (14768 : ℝ) • mon 4 6 + (-12560 : ℝ) • mon 4 4 +
    (4216 : ℝ) • mon 4 2 + (-408 : ℝ) • mon 4 0 + (28 : ℝ) • mon 3 13) +
    ((-496 : ℝ) • mon 3 11 + (2960 : ℝ) • mon 3 9 + (-8096 : ℝ) • mon 3 7 +
    (10284 : ℝ) • mon 3 5 + (-5216 : ℝ) • mon 3 3))) +
    ((((888 : ℝ) • mon 3 1 + (64 : ℝ) • mon 2 12 + (-808 : ℝ) • mon 2 10 +
    (3240 : ℝ) • mon 2 8 + (-5576 : ℝ) • mon 2 6 + (4216 : ℝ) • mon 2 4) +
    ((-1296 : ℝ) • mon 2 2 + (128 : ℝ) • mon 2 0 + (-12 : ℝ) • mon 1 13 +
    (140 : ℝ) • mon 1 11 + (-684 : ℝ) • mon 1 9)) +
    (((1644 : ℝ) • mon 1 7 + (-1928 : ℝ) • mon 1 5 + (888 : ℝ) • mon 1 3 +
    (-144 : ℝ) • mon 1 1 + (-8 : ℝ) • mon 0 12 + (88 : ℝ) • mon 0 10) +
    ((-352 : ℝ) • mon 0 8 + (600 : ℝ) • mon 0 6 + (-408 : ℝ) • mon 0 4 +
    (128 : ℝ) • mon 0 2 + (-16 : ℝ) • mon 0 0)))))

private theorem eval3 : L c3 = -11655168 := by
  unfold c3
  simp only [map_add, map_smul, h, smul_eq_mul]
  norm_num [gm]

-- divide coefficient 3 by 3
def c4 : ℝ × ℝ → ℝ :=
    (((((((1 : ℝ) • mon 16 8 + (-4 : ℝ) • mon 16 6 + (6 : ℝ) • mon 16 4 +
    (-4 : ℝ) • mon 16 2 + (1 : ℝ) • mon 16 0) +
    ((-4 : ℝ) • mon 15 9 + (16 : ℝ) • mon 15 7 +
    (-24 : ℝ) • mon 15 5 + (16 : ℝ) • mon 15 3)) +
    (((-4 : ℝ) • mon 15 1 + (8 : ℝ) • mon 14 10 +
    (-56 : ℝ) • mon 14 8 + (144 : ℝ) • mon 14 6) +
    ((-168 : ℝ) • mon 14 4 + (88 : ℝ) • mon 14 2 +
    (-16 : ℝ) • mon 14 0 + (-12 : ℝ) • mon 13 11))) +
    ((((144 : ℝ) • mon 13 9 + (-464 : ℝ) • mon 13 7 +
    (616 : ℝ) • mon 13 5 + (-356 : ℝ) • mon 13 3) +
    ((72 : ℝ) • mon 13 1 + (14 : ℝ) • mon 12 12 +
    (-228 : ℝ) • mon 12 10 + (994 : ℝ) • mon 12 8)) +
    (((-1896 : ℝ) • mon 12 6 + (1738 : ℝ) • mon 12 4 +
    (-708 : ℝ) • mon 12 2 + (102 : ℝ) • mon 12 0) +
    ((-12 : ℝ) • mon 11 13 + (256 : ℝ) • mon 11 11 +
    (-1712 : ℝ) • mon 11 9 + (4544 : ℝ) • mon 11 7)))) +
    (((((-5356 : ℝ) • mon 11 5 + (2688 : ℝ) • mon 11 3 +
    (-472 : ℝ) • mon 11 1 + (8 : ℝ) • mon 10 14) +
    ((-228 : ℝ) • mon 10 12 + (2112 : ℝ) • mon 10 10 +
    (-7252 : ℝ) • mon 10 8 + (11288 : ℝ) • mon 10 6)) +
    (((-8340 : ℝ) • mon 10 4 + (2768 : ℝ) • mon 10 2 +
    (-324 : ℝ) • mon 10 0 + (-4 : ℝ) • mon 9 15) +
    ((144 : ℝ) • mon 9 13 + (-1712 : ℝ) • mon 9 11 +
    (8288 : ℝ) • mon 9 9 + (-18364 : ℝ) • mon 9 7))) +
    ((((19224 : ℝ) • mon 9 5 + (-8816 : ℝ) • mon 9 3 +
    (1432 : ℝ) • mon 9 1 + (1 : ℝ) • mon 8 16) +
    ((-56 : ℝ) • mon 8 14 + (994 : ℝ) • mon 8 12 +
    (-7252 : ℝ) • mon 8 10 + (21934 : ℝ) • mon 8 8)) +
    (((-30424 : ℝ) • mon 8 6 + (19506 : ℝ) • mon 8 4 +
    (-5500 : ℝ) • mon 8 2 + (525 : ℝ) • mon 8 0) +
    ((16 : ℝ) • mon 7 15 + (-464 : ℝ) • mon 7 13 +
    (4544 : ℝ) • mon 7 11 + (-18364 : ℝ) • mon 7 9))))) +
    ((((((34976 : ℝ) • mon 7 7 + (-32280 : ℝ) • mon 7 5 +
    (13488 : ℝ) • mon 7 3 + (-2044 : ℝ) • mon 7 1) +
    ((-4 : ℝ) • mon 6 16 + (144 : ℝ) • mon 6 14 +
    (-1896 : ℝ) • mon 6 12 + (11288 : ℝ) • mon 6 10)) +
    (((-30424 : ℝ) • mon 6 8 + (38496 : ℝ) • mon 6 6 +
    (-22192 : ℝ) • mon 6 4 + (5448 : ℝ) • mon 6 2) +
    ((-412 : ℝ) • mon 6 0 + (-24 : ℝ) • mon 5 15 +
    (616 : ℝ) • mon 5 13 + (-5356 : ℝ) • mon 5 11))) +
    ((((19224 : ℝ) • mon 5 9 + (-32280 : ℝ) • mon 5 7 +
    (25968 : ℝ) • mon 5 5 + (-9572 : ℝ) • mon 5 3) +
    ((1296 : ℝ) • mon 5 1 + (6 : ℝ) • mon 4 16 +
    (-168 : ℝ) • mon 4 14 + (1738 : ℝ) • mon 4 12)) +
    (((-8340 : ℝ) • mon 4 10 + (19506 : ℝ) • mon 4 8 +
    (-22192 : ℝ) • mon 4 6 + (11566 : ℝ) • mon 4 4) +
    ((-2564 : ℝ) • mon 4 2 + (176 : ℝ) • mon 4 0 +
    (16 : ℝ) • mon 3 15 + (-356 : ℝ) • mon 3 13)))) +
    (((((2688 : ℝ) • mon 3 11 + (-8816 : ℝ) • mon 3 9 +
    (13488 : ℝ) • mon 3 7 + (-9572 : ℝ) • mon 3 5) +
    ((3136 : ℝ) • mon 3 3 + (-392 : ℝ) • mon 3 1 +
    (-4 : ℝ) • mon 2 16 + (88 : ℝ) • mon 2 14)) +
    (((-708 : ℝ) • mon 2 12 + (2768 : ℝ) • mon 2 10 +
    (-5500 : ℝ) • mon 2 8 + (5448 : ℝ) • mon 2 6) +
    ((-2564 : ℝ) • mon 2 4 + (544 : ℝ) • mon 2 2 +
    (-40 : ℝ) • mon 2 0 + (-4 : ℝ) • mon 1 15))) +
    ((((72 : ℝ) • mon 1 13 + (-472 : ℝ) • mon 1 11 +
    (1432 : ℝ) • mon 1 9 + (-2044 : ℝ) • mon 1 7) +
    ((1296 : ℝ) • mon 1 5 + (-392 : ℝ) • mon 1 3 +
    (48 : ℝ) • mon 1 1 + (1 : ℝ) • mon 0 16)) +
    (((-16 : ℝ) • mon 0 14 + (102 : ℝ) • mon 0 12 +
    (-324 : ℝ) • mon 0 10 + (525 : ℝ) • mon 0 8) +
    ((-412 : ℝ) • mon 0 6 + (176 : ℝ) • mon 0 4 +
    (-40 : ℝ) • mon 0 2 + (4 : ℝ) • mon 0 0))))))

private theorem eval4 : L c4 = 760471104 := by
  unfold c4
  simp only [map_add, map_smul, h, smul_eq_mul]
  norm_num [gm]

-- divide coefficient 4 by 1

omit h in
theorem expand (t : ℝ) :
    cost t = (1/81 : ℝ) • c0 + (t/27) • c1 + (t^2/9) • c2 + (t^3/3) • c3 + t^4 • c4 := by
  funext z
  simp only [cost, u, v, ψ, a, b, c0, c1, c2, c3, c4, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mon]
  ring

/-- The expanded quartic, conditional only on the joint moment rule. -/
theorem quartic (t : ℝ) :
    L (cost t) = 128/81 - 640*t/27 + 144128*t^2/9 - 3885056*t^3 + 760471104*t^4 := by
  rw [expand]
  simp only [map_add, map_smul, smul_eq_mul, eval0 L h, eval1 L h,
    eval2 L h, eval3 L h, eval4 L h]
  ring

theorem strictGain :
    L (cost (1/1000)) < 156944/100000 ∧ 156944/100000 < L (cost 0) := by
  rw [quartic L h, quartic L h]
  norm_num

end
end TransportAudit.Arrays
