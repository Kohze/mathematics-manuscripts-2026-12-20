import TransportAudit.FiveCovariance

noncomputable section
namespace TransportAudit.Five

open Matrix

def realU (r : ℝ) : Vec ℝ := ![-(r*r-1), 0, 1+(r*r-1)]
def realV (r : ℝ) : Vec ℝ := ![-r, 1, r]
def zrow (s : ℂ) : Vec ℂ := ![s^2,s,1-s^2]
def complexify {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i => x i
def pair (x : Point) (u v : Vec ℝ) := qform (cov x).adjugate u v

lemma metric_system {x : Point} (hx : system x = 0) :
    pair x (realU (x 4)) (realU (x 4)) =
      (x 4*x 4-1) * pair x (realV (x 4)) (realV (x 4)) ∧
    2 * pair x (realU (x 4)) (realV (x 4)) =
      x 4 * pair x (realV (x 4)) (realV (x 4)) := by
  have h2 := congrFun hx 2
  have h3 := congrFun hx 3
  simp [pair, realU, realV, cov_adj]
  norm_num [system,equations] at h2 h3
  exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩

lemma vec_expand {A : Type} (x : Vec A) : x = ![x 0,x 1,x 2] := by
  funext i
  fin_cases i <;> rfl

lemma pair_expand (x : Point) (u v : Vec ℝ) :
    pair x u v = adjForm x (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  rw [← cov_adj, ← vec_expand, ← vec_expand]
  rfl

lemma pair_symm (x : Point) (u v : Vec ℝ) : pair x u v = pair x v u := by
  rw [pair_expand, pair_expand, adj_symm]

lemma pair_cast (x : Point) (u v : Vec ℝ) :
    qform (cov (complexify x)).adjugate (complexify u) (complexify v) =
    (pair x u v : ℂ) := by
  rw [vec_expand (complexify u), vec_expand (complexify v), cov_adj, pair_expand]
  simp [adjForm, complexify]

lemma z_split {r : ℝ} {s : ℂ} (h : s^2 + r*s + ((r : ℂ)^2-1) = 0) :
    zrow s = complexify (realU r) + s • complexify (realV r) := by
  funext i
  fin_cases i <;> simp [complexify, realU, realV, zrow]
  · linear_combination h
  · linear_combination -h

lemma angle {x : Point} (hx : system x = 0) {s : ℂ}
    (hs : s^2 + x 4*s + ((x 4 : ℂ)^2-1) = 0) :
    qform (cov (complexify x))⁻¹ (zrow s) (zrow s) = 0 := by
  apply qform_inv
  obtain ⟨ha,hb⟩ := metric_system hx
  let u := realU (x 4)
  let v := realV (x 4)
  have hc : (pair x u u : ℂ) = ((x 4 : ℂ)^2-1) * (pair x v v : ℂ) := by
    simpa [u,v,sq] using congrArg Complex.ofReal ha
  have hd : 2 * (pair x u v : ℂ) = (x 4 : ℂ) * (pair x v v : ℂ) := by
    simpa [u,v] using congrArg Complex.ofReal hb
  rw [z_split hs]
  simp only [qform, mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e := pair_cast x
  unfold qform at e
  simp only [e]
  rw [pair_symm x v u, hc]
  linear_combination s * hd + (pair x v v : ℂ) * hs

end TransportAudit.Five
