import TransportAudit.TriVolume

noncomputable section
namespace TransportAudit.Three

variable {a b c μ v p q r : ℝ}

lemma root_data (hc : a+b+c = 0) (hv : 0 < v)
    (g : Gaussian (a-μ) (b-μ) (c-μ) p q r v) :
    2*μ^3 = -(a*b*c) ∧ v = variance a b c μ := by
  have n := necessity hv g
  have he : v = variance a b c μ := by
    have e := n.two
    unfold pair at e
    unfold variance pair
    linear_combination e/3 + 2*μ/3*hc
  refine ⟨?_,he⟩
  have e := n.three
  rw [he] at e
  unfold variance pair at e
  linear_combination e + (a*b+a*c+b*c)/3*hc

lemma same_nodes {x y z p' q' r' : ℝ}
    (hxy : x < y) (hyz : y < z)
    (g : Gaussian x y z p q r v) (g' : Gaussian x y z p' q' r' v) :
    p'=p ∧ q'=q ∧ r'=r := by
  have hxz := hxy.trans hyz
  exact ⟨(identify hxy.ne hxz.ne g').trans (identify hxy.ne hxz.ne g).symm,
    (identify hyz.ne hxy.ne' (rotate g')).trans (identify hyz.ne hxy.ne' (rotate g)).symm,
    (identify hxz.ne' hyz.ne' (rotate (rotate g'))).trans
      (identify hxz.ne' hyz.ne' (rotate (rotate g))).symm⟩

lemma centered (hc : a+b+c=0) (hab : a<b) (hbc : b<c) :
    ∃ μ v p q r : ℝ, 0<v ∧ Gaussian (a-μ) (b-μ) (c-μ) p q r v ∧
      ∀ μ' v' p' q' r' : ℝ, 0<v' → Gaussian (a-μ') (b-μ') (c-μ') p' q' r' v' →
        μ'=μ ∧ v'=v ∧ p'=p ∧ q'=q ∧ r'=r := by
  obtain ⟨μ,hμ⟩ := odd_root (-(a*b*c)/2)
  have he : 2*μ^3 = -(a*b*c) := by linarith
  have hv := variance_pos hc he hab.ne (hab.trans hbc).ne hbc.ne
  have hxy := sub_lt_sub_right hab μ
  have hyz := sub_lt_sub_right hbc μ
  have g := rule hxy.ne (hxy.trans hyz).ne hyz.ne (shift_nodes hc he)
  refine ⟨μ,_,_,_,_,hv,g,?_⟩
  intro μ' v' p' q' r' hv' g'
  obtain ⟨h1,h2⟩ := root_data hc hv' g'
  have hu : μ' = μ := one_root (by linarith)
  subst μ'
  subst v'
  exact ⟨rfl,rfl,same_nodes hxy hyz g g'⟩

/-- All four moment equations, positivity, uniqueness and the sharp
product bound for arbitrary three ordered sites, in original coordinates. -/
theorem three_sites (hab : a<b) (hbc : b<c) :
    ∃ μ v p q r : ℝ, 0<v ∧ 0<p ∧ 0<q ∧ 0<r ∧
      Gaussian (a-μ) (b-μ) (c-μ) p q r v ∧
      p*q*r ≤ 1/54 ∧ (p*q*r=1/54 ↔ a+c=2*b) ∧
      ∀ μ' v' p' q' r' : ℝ, 0<v' → Gaussian (a-μ') (b-μ') (c-μ') p' q' r' v' →
        μ'=μ ∧ v'=v ∧ p'=p ∧ q'=q ∧ r'=r := by
  let t := (a+b+c)/3
  have hc : a-t+(b-t)+(c-t)=0 := by unfold t; ring
  obtain ⟨m,v,p,q,r,hv,g,hu⟩ := centered hc (sub_lt_sub_right hab t) (sub_lt_sub_right hbc t)
  have hs : Gaussian (a-(m+t)) (b-(m+t)) (c-(m+t)) p q r v := by
    rw [add_comm m t,← sub_sub,← sub_sub,← sub_sub]
    exact g
  refine ⟨m+t,v,p,q,r,hv,positive hv g,positive hv (rotate g),positive hv (rotate (rotate g)),
    hs,maximum hv g,?_,?_⟩
  · rw [progression hv hs (sub_lt_sub_right hab _) (sub_lt_sub_right hbc _)]
    constructor <;> intro h <;> linarith
  · intro μ' v' p' q' r' hv' g'
    have g'' : Gaussian (a-t-(μ'-t)) (b-t-(μ'-t)) (c-t-(μ'-t)) p' q' r' v' := by
      simpa using g'
    obtain ⟨h1,h2,h3⟩ := hu (μ'-t) _ _ _ _ hv' g''
    exact ⟨by linarith,h2,h3⟩

end TransportAudit.Three
