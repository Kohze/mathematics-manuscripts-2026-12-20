import TransportAudit.ThetaCore

/-! Poisson summation for the two index sets. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

variable {s : ℝ}

theorem thetaInt (hs : 0 < s) :
    (∑' (n : ℤ), exp (-s * (n:ℝ)^2)) = 1 + 2 * T 1 s := by
  let z : ℤ → ℝ := fun n => exp (-s * (n:ℝ)^2)
  have hg : HasSum (g 1 s) (T 1 s) := (g_sum (by decide) hs).hasSum
  have he : HasSum (fun n : ℕ => z (n:ℤ)) (T 1 s + 1) := by
    have hh := (hasSum_nat_add_iff (f := fun n : ℕ => z (n:ℤ)) (g := T 1 s) 1).1
    simp [z] at hh
    simp only [z, Int.cast_natCast, neg_mul]
    apply hh
    convert! hg using 1
    funext n
    simp [g,v]
  have ho : HasSum (fun n : ℕ => z (-(n+1:ℤ))) (T 1 s) := by
    convert! hg using 1
    funext n
    simp [g,v,z,hs.ne']
    ring
  rw [show 1+2*T 1 s = (T 1 s+1)+T 1 s by ring]
  exact (HasSum.of_nat_of_neg_add_one (f := z) he ho).tsum_eq

theorem poisson (hs : 0 < s) :
    T 1 s = √π / (2 * √s) * (1 + 2*T 1 (π^2/s)) - 1/2 := by
  have hp := Real.tsum_exp_neg_mul_int_sq (a := s/π) (by positivity)
  rw [show -π * (s/π) = -s by field_simp, show -π/(s/π) = -(π^2/s) by field_simp,
      thetaInt hs, thetaInt (by positivity), ← sqrt_eq_rpow, sqrt_div hs.le] at hp
  rw [one_div, inv_div] at hp
  rw [show √π / (2 * √s) = (√π / √s)/2 by ring]
  linarith

theorem oddSplit (hs : 0 < s) : T 2 s = T 1 s - T 1 (4*s) := by
  have he : HasSum (fun n : ℕ => g 1 s (2*n)) (T 2 s) := by
    convert! (g_sum (h := 2) (by decide) hs).hasSum using 1
    funext n
    simp [g,v]
  have ho : HasSum (fun n : ℕ => g 1 s (2*n+1)) (T 1 (4*s)) := by
    convert! (g_sum (h := 1) (by decide) (by positivity : 0 < 4*s)).hasSum using 1
    funext n
    simp [g,v]
    ring
  have hx := (HasSum.even_add_odd (f := g 1 s) he ho).tsum_eq
  exact eq_sub_of_add_eq hx.symm

theorem poissonOdd (hs : 0 < s) :
    T 2 s = √π / (4 * √s) * (1 - (2*T 1 (π^2/(4*s)) - 4*T 1 (4*(π^2/(4*s))))) := by
  rw [oddSplit hs, poisson hs, poisson (s := 4*s) (by positivity), sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num, show (4:ℝ)*(π^2/(4*s)) = π^2/s by ring]
  ring

end TransportAudit.Theta
