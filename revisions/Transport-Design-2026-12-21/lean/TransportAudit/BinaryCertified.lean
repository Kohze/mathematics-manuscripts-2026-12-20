import TransportAudit.BinaryEntries

noncomputable section
namespace TransportAudit.Binary

lemma choose_L (a b c : ℝ) (hb : b ≠ 0) : ∃ z, 0<z ∧ X a z ≠ 0 ∧ L a b c z ≠ 0 := by
  by_cases hc : c = 0
  · subst c
    have hh : L0 a b 0 ≠ 0 := by
      rw [start0]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) (by positivity)) (by norm_num)
    obtain ⟨z,hz,hx,he⟩ := choose_scale (X a) (L0 a b) (by unfold X; fun_prop)
      (by unfold L0 R X E F; fun_prop) (by norm_num [X]) hh
    exact ⟨z,hz,hx,by rw [factored]; exact mul_ne_zero hz.ne' he⟩
  · refine choose_scale _ _ (by unfold X; fun_prop) (by unfold L R X E F G; fun_prop)
      (by norm_num [X]) ?_
    rw [start]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hc) (by norm_num)

lemma choose_M (a c : ℝ) : ∃ z, 0<z ∧ X a z ≠ 0 ∧ M a c z ≠ 0 := by
  by_cases hc : c = 0
  · subst c
    obtain ⟨z,hz,hx,he⟩ := choose_scale (X a) (M0 a) (by unfold X; fun_prop)
      (by unfold M0 R X j; fun_prop) (by norm_num [X]) (by rw [start20]; norm_num)
    exact ⟨z,hz,hx,by rw [factored2]; exact mul_ne_zero hz.ne' he⟩
  · refine choose_scale _ _ (by unfold X; fun_prop) (by unfold M R X G j; fun_prop)
      (by norm_num [X]) ?_
    rw [start2]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (by positivity)) (by norm_num)

/-- A nonsingular binary cubic certificate exists for every target tensor. -/
theorem binary (a b c d : ℝ) : ∃ z h, certificate a b c d z h := by
  by_cases hb : b = 0
  · subst b
    obtain ⟨z,hz,hx,he⟩ := choose_M a c
    rw [scaled2 a c z hz] at he
    obtain ⟨h,hq,hd⟩ := degree_two (Xnz hz hx) (right_ne_zero_of_mul he) d (e a z) (m c z) (3*z*d/2)
    exact ⟨z,h,hz,hq,by simpa [f] using hd⟩
  · obtain ⟨z,hz,hx,he⟩ := choose_L a b c hb
    rw [scaled a b c z hz] at he
    obtain ⟨h,hq,hd⟩ := degree_three (Xnz hz hx) (right_ne_zero_of_mul he) d (j a z) (m c z) (3*z*d/2)
    exact ⟨z,h,hz,hq,hd⟩

end TransportAudit.Binary
