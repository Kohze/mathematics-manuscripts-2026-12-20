import TransportAudit.BinaryCertified
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace TransportAudit.Binary

structure Pair (P Q R x b c y : ℝ) where
  α : ℝ
  β : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  t : ℝ
  root1 : P*u^2+Q*u*v+R*v^2 = 0
  root2 : P*w^2+Q*w*t+R*t^2 = 0
  sep : u*t ≠ v*w
  first : α*u^3 + β*w^3 = x
  second : α*u^2*v + β*w^2*t = b
  third : α*u*v^2 + β*w*t^2 = c
  fourth : α*v^3 + β*t^3 = y

variable {P Q R x b c y : ℝ}

lemma Pair.coeffs (h : Pair P Q R x b c y) (hn : b*c-x*y ≠ 0) : h.α ≠ 0 ∧ h.β ≠ 0 := by
  obtain ⟨α,β,u,v,w,t,_,_,_,hf,hs,ht,hl⟩ := h
  change α ≠ 0 ∧ β ≠ 0
  rw [← hf,← hs,← ht,← hl] at hn
  constructor <;> intro he <;> apply hn <;> rw [he] <;> ring

lemma vertical (hq : Q ≠ 0) (h1 : P*x+Q*b+R*c=0) (h2 : P*b+Q*c+R*y=0)
    (hr : R = 0) : Nonempty (Pair P Q R x b c y) := by
  subst R
  let a := -P/Q
  have ha : Q*a = -P := by unfold a; field_simp
  have hb : x*a=b := by
    apply mul_left_cancel₀ hq
    linear_combination x*ha - h1
  have hc : b*a=c := by
    apply mul_left_cancel₀ hq
    linear_combination b*ha - h2
  refine ⟨⟨x,y-x*a^3,1,a,0,1,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · linarith
  · ring
  · simp
  · ring
  · linear_combination hb
  · linear_combination a*hb + hc
  · ring

lemma horizontal {u v : ℝ} (hu : P+Q*u+R*u^2=0) (hv : P+Q*v+R*v^2=0)
    (huv : u≠v) (hr : R ≠ 0) (h1 : P*x+Q*b+R*c=0) (h2 : P*b+Q*c+R*y=0) :
    Nonempty (Pair P Q R x b c y) := by
  let A := (b-x*v)/(u-v)
  let B := x-A
  have h0 : A+B=x := by unfold B; ring
  have hb : A*u+B*v=b := by
    have hh : A*(u-v)=b-x*v := div_mul_cancel₀ _ (sub_ne_zero.mpr huv)
    unfold B
    linear_combination hh
  have hc : A*u^2+B*v^2=c := by
    apply mul_left_cancel₀ hr
    linear_combination A*hu + B*hv - h1 - P*h0 - Q*hb
  have hy : A*u^3+B*v^3=y := by
    apply mul_left_cancel₀ hr
    linear_combination A*u*hu + B*v*hv - h2 - P*hb - Q*hc
  refine ⟨⟨A,B,1,u,1,v,?_,?_,?_,?_,?_,?_,hy⟩⟩
  · simpa using hu
  · simpa using hv
  · simpa using huv.symm
  · simpa using h0
  · simpa using hb
  · simpa using hc

lemma split_cubes (hq : Q ≠ 0) (hd : 4*P*R < Q^2)
    (h1 : P*x+Q*b+R*c=0) (h2 : P*b+Q*c+R*y=0) : Nonempty (Pair P Q R x b c y) := by
  by_cases hr : R=0
  · exact vertical hq h1 h2 hr
  have ht := sub_pos.mpr hd
  let s := Real.sqrt (Q^2-4*P*R)
  have he : s^2 = Q^2-4*P*R := Real.sq_sqrt ht.le
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  refine horizontal (u:=(-Q+s)/(2*R)) (v:=(-Q-s)/(2*R)) ?_ ?_ ?_ hr h1 h2
  · field_simp
    linear_combination he
  · field_simp
    linear_combination he
  · apply mt (div_left_inj' (show 2*R ≠ 0 by positivity)).mp
    linarith

end TransportAudit.Binary
