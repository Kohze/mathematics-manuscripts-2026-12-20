import TransportAudit.ThetaPoisson
import TransportAudit.ThetaError
import TransportAudit.ThetaDerivative

/-! Normalized theta series and uniform derivative envelopes down to zero. -/
noncomputable section
namespace TransportAudit.Theta
open Real Filter Topology Set

def aa : ℝ := 1/√π
def bb : ℝ := 3 * √π / π^2
def jj (r : ℝ) : ℝ := 4 * r * √π / π^2
def rr : ℝ := √2/2
def cc : ℝ := jj rr
def Z (h : ℕ) (r t : ℝ) : ℝ := S h ((r*t)^2) / S h 0
def Y (h : ℕ) (r t : ℝ) : ℝ := 2*r^2*t * T h ((r*t)^2) / S h 0

variable {h : ℕ} {r t : ℝ}

theorem Zstart (hh : 1 ≤ h) (r : ℝ) : Z h r 0 = 1 := by
  simp [Z, (Spos (s:=0) hh le_rfl).ne']

theorem Zpos (hh : 1 ≤ h) (r t : ℝ) : 0 < Z h r t :=
  div_pos (Spos hh (sq_nonneg _)) (Spos hh le_rfl)

theorem Zderiv (hh : 1 ≤ h) (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (Z h r) (-Y h r t) t := by
  have ha : HasDerivAt (fun x => (r*x)^2) (2*r^2*t) t := by
    convert! (((hasDerivAt_id' t).const_mul r).pow 2) using 1
    simp
    ring
  have hb := (hasDerivS hh (show 0 < (r*t)^2 by positivity)).comp t ha
  convert! hb.div_const (S h 0) using 1
  unfold Y
  ring

theorem Zcontinuity (hh : 1 ≤ h) (r : ℝ) : Continuous (Z h r) := by
  have hc : Continuous (fun t : ℝ => S h ((r*t)^2)) :=
    (continuousS hh).comp_continuous (by fun_prop : Continuous (fun t : ℝ => (r*t)^2))
      (fun t => mem_Ici.mpr (sq_nonneg (r*t)))
  exact hc.div_const _

theorem Yfull (ht : 0 < t) : Y 1 1 t = 2*bb*(1+2*T 1 (π^2/t^2)-aa*t) := by
  unfold Y aa bb
  rw [one_mul, poisson (by positivity), Real.sqrt_sq ht.le, Sstart]
  field_simp
  ring

theorem Yodd (hr : 0 < r) (ht : 0 < t) :
    Y 2 r t = jj r * (1-(2*T 1 (π^2/(4*(r*t)^2))-4*T 1 (4*(π^2/(4*(r*t)^2))))) := by
  unfold Y jj
  rw [poissonOdd (by positivity), Real.sqrt_sq (by positivity), SoddStart]
  field_simp
  ring

theorem tbound (ht2 : t^2 ≤ 3/4) : t ≤ 87/100 := by nlinarith
theorem YfullBounds (ht : 0 < t) (ht2 : t^2 ≤ 3/4) :
    2*bb*(1-aa*t) ≤ Y 1 1 t ∧ Y 1 1 t ≤ 2*bb*(1+t/1000-aa*t) := by
  have hp : 9.8 ≤ π^2 / t^2 * t^2 := by rw [div_mul_cancel₀ _ (by positivity)]; nlinarith [pi_gt_d2]
  have hc := scaleTall ht (tbound ht2) ht2 hp
  have hh : 0 < bb := by unfold bb; positivity
  rw [Yfull ht]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Tpos (h:=1) (by decide) (by positivity : 0 < π^2/t^2)]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith

theorem YoddBounds (ht : 0 < t) (ht2 : t^2 ≤ 3/4) (hr : 0 < r) (hr' : r ≤ 3/4) :
    jj r * (1-t/80) ≤ Y 2 r t ∧ Y 2 r t ≤ jj r := by
  have hp : 4.36 ≤ π^2/(4*(r*t)^2)*t^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hi : 4.36*4*r^2 ≤ π^2 := by nlinarith [pi_gt_d2]
    nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg t)]
  obtain ⟨hl,hu⟩ := scaleT ht (tbound ht2) ht2 hp
  have hh : 0 < jj r := by unfold jj; positivity
  rw [Yodd hr ht]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hh.le
    linarith [Tpos (h:=1) (by decide) (by positivity : 0 < 4*(π^2/(4*(r*t)^2)))]
  · exact mul_le_of_le_one_right hh.le (sub_le_self _ (oddErrorPos hl))

end TransportAudit.Theta
