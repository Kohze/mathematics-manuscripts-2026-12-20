import TransportAudit.Packing
import TransportAudit.Period

/-! Sharpness, with both signs of the transverse generator allowed. -/
noncomputable section
namespace TransportAudit.Spectrum
open scoped goldenRatio

variable {a b : ℝ}

def point (a b : ℝ) (i j : ℤ) : Plane := (a*(j-ψ*i), b*(j-φ*i))

def golden (a b : ℝ) : AddSubgroup Plane where
  carrier := {v | ∃ i j : ℤ, v = point a b i j}
  zero_mem' := ⟨0,0,by ext <;> simp [point]⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i+k,j+l,by ext <;> simp [point] <;> ring⟩
  neg_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨-i,-j,by ext <;> simp [point] <;> ring⟩

lemma product (i j : ℤ) : (point a b i j).1 * (point a b i j).2 =
    (a*b)*((j^2-i*j-i^2:ℤ):ℝ) := by
  unfold point
  push_cast
  have E : ((j:ℝ)-ψ*i) * ((j:ℝ)-φ*i) =
      (j:ℝ)^2 - i*j - i^2 := by
    linarith only [congrArg (· * ((i:ℝ)*j)) Real.goldenRatio_add_goldenConj,
      congrArg (· * (i:ℝ)^2) Real.goldenRatio_mul_goldenConj]
  rw [← E]
  ring

lemma coord_nonzero (i j : ℤ) (ne : point a b i j ≠ 0) (z : ℝ) (hz : Irrational z) :
    (j:ℝ)-z*i ≠ 0 := by
  intro e
  by_cases hi : i = 0
  · have hj : j = 0 := by simpa [hi] using e
    apply ne
    ext <;> simp [point,hi,hj]
  · have hi' : (i:ℝ) ≠ 0 := by exact_mod_cast hi
    exact hz.ne_rational j i ((eq_div_iff hi').mpr (by linarith))

lemma goldenStrong (h : 5*(a*b)^2 = 1) : Strong (golden a b) := by
  rintro _ ⟨i,j,rfl⟩ ne
  have hn : a*b ≠ 0 := by intro e; norm_num [e] at h
  have ha := left_ne_zero_of_mul hn
  have hb := right_ne_zero_of_mul hn
  have hx : (point a b i j).1 ≠ 0 :=
    mul_ne_zero ha (coord_nonzero i j ne ψ Real.goldenConj_irrational)
  have hy : (point a b i j).2 ≠ 0 :=
    mul_ne_zero hb (coord_nonzero i j ne φ Real.goldenRatio_irrational)
  have hk := mul_ne_zero hx hy
  rw [product] at hk
  let k : ℤ := j^2-i*j-i^2
  have kn : k ≠ 0 := by
    intro e
    change a*b*(k:ℝ) ≠ 0 at hk
    simp [e] at hk
  have sk : (1:ℝ) ≤ (k:ℝ)^2 := by
    rcases lt_or_gt_of_ne kn with h₁ | h₁
    · have h₂ : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    · have h₂ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  rw [mul_assoc, ← mul_pow, product, mul_pow]
  change 1 ≤ 16*((a*b)^2*(k:ℝ)^2)
  nlinarith [mul_le_mul_of_nonneg_left sk (sq_nonneg (a*b))]

lemma goldenRank (h : 5*(a*b)^2 = 1) : RankTwo (golden a b) := by
  refine ⟨point a b 1 0, ⟨1,0,rfl⟩, point a b 0 1, ⟨0,1,rfl⟩, ?_, ?_⟩
  · have hn : a*b ≠ 0 := by intro e; norm_num [e] at h
    have hg : φ-ψ ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (Real.goldenConj_neg.trans Real.goldenRatio_pos))
    convert! mul_ne_zero hn hg using 1
    simp [point]
    ring
  · rintro _ ⟨i,j,rfl⟩
    exact ⟨i,j,by simp [point]; ring,by simp [point]; ring⟩

lemma step (a b : ℝ) (i j : ℤ) :
    flip (zoom φ (point a b i j)) = point a b (i-j) (-i) := by
  apply Prod.ext
  · simp only [flip,zoom,point,Int.cast_sub,Int.cast_neg]
    rw [div_eq_mul_inv,Real.inv_goldenRatio]
    linarith only [congrArg (· * (a*i)) Real.goldenConj_sq]
  · simp [flip,zoom,point]
    linarith only [congrArg (· * (b*i)) Real.goldenRatio_sq]

lemma goldenFlip (a b : ℝ) (v : Plane) :
    v ∈ flow (golden a b) φ ↔ flip v ∈ golden a b := by
  constructor
  · intro hv
    obtain ⟨i,j,e⟩ : ∃ i j, back φ v = point a b i j := hv
    refine ⟨i-j,-i,?_⟩
    rw [← step,e.symm,zoomBack Real.goldenRatio_pos]
  · rintro ⟨i,j,e⟩
    have z := step a b (-j) (-j-i)
    rw [show -j-(-j-i) = i by omega, neg_neg, ← e] at z
    have t := congrArg flip z
    simp only [flip_flip] at t
    rw [← t]
    exact zoom_mem Real.goldenRatio_pos ⟨-j,-j-i,rfl⟩

def flipped {L M : AddSubgroup Plane} (h : ∀ v, v ∈ L ↔ flip v ∈ M) : Upper L ≃ Upper M where
  toFun v := ⟨flip v.val,(h _).mp v.property.1,v.property.2⟩
  invFun v := ⟨flip v.val,(h _).mpr (by simpa using v.property.1),v.property.2⟩
  left_inv v := Subtype.ext (flip_flip v.val)
  right_inv v := Subtype.ext (flip_flip v.val)

theorem goldenPeriod (a b u : ℝ) :
    profile (golden a b) (φ^2*u) = profile (golden a b) u := by
  rw [← flow_profile _ Real.goldenRatio_pos]
  unfold profile
  rw [← (flipped (goldenFlip a b)).tsum_eq]
  congr 1
  apply tsum_congr
  intro v
  simp [flipped,flip]

theorem sharpPeriod (h : 5*(a*b)^2 = 1) :
    Regular (golden a b) ∧
    IsLeast {r : ℝ | 1 < r ∧ ∀ u : ℝ, 0 < u →
      profile (golden a b) (r^2*u) = profile (golden a b) u} φ := by
  have H := regular (goldenStrong h)
  exact ⟨H, ⟨Real.one_lt_goldenRatio, fun u _ => goldenPeriod _ _ u⟩,
    fun _ e => periodBound H (goldenRank h) e.1 e.2⟩

end TransportAudit.Spectrum
