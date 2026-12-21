import TransportAudit.FiveReal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace TransportAudit.Five

open Matrix

abbrev Mat (A : Type) := Matrix (Fin 3) (Fin 3) A
abbrev Vec (A : Type) := Fin 3 → A

def cov {A : Type} [CommRing A] (p : I → A) : Mat A :=
  let b := p 0 - p 3
  let y := p 1
  let h := p 2
  !![p 0 + p 3 - b*b, -(b*y), -(b*h);
    -(b*y), y-y*y, -(y*h);
    -(b*h), -(y*h), h-h*h]

set_option maxHeartbeats 600000 in
lemma det_cov (p : Point) :
    (cov p).det = p 1 * p 2 * ((p 0 + p 3) * pZero 1 p + 4 * p 0 * p 3) := by
  rw [Matrix.det_fin_three]
  simp [cov, pZero]
  ring

lemma det_positive {p : Point} (hp : p ∈ cube center radius) : 0 < (cov p).det := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := feasible hp
  rw [det_cov]
  positivity

def qform {A : Type} [CommRing A] (M : Mat A) (u v : Vec A) : A := u ⬝ᵥ (M *ᵥ v)

set_option maxHeartbeats 1600000 in
lemma cov_adj {A : Type} [CommRing A] (p : I → A) (a b c u v w : A) :
    qform (cov p).adjugate ![a,b,c] ![u,v,w] = adjForm p a b c u v w := by
  rw [Matrix.adjugate_fin_three]
  simp [qform, cov, adjForm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

lemma adj_symm {A : Type} [CommRing A] (p : I → A) (a b c u v w : A) :
    adjForm p a b c u v w = adjForm p u v w a b c := by
  unfold adjForm
  ring

lemma qform_inv {A : Type} [Field A] (M : Mat A) (u : Vec A)
    (h : qform M.adjugate u u = 0) : qform M⁻¹ u u = 0 := by
  unfold qform at *
  rw [Matrix.inv_def, smul_mulVec, dotProduct_smul, h, smul_zero]

end TransportAudit.Five
