import TransportAudit.TriCubic

noncomputable section
namespace TransportAudit.Binary

open Filter Topology

def p (b c d h : ℝ) : ℝ := b*(d-h)-c^2
def q (b c d x h : ℝ) : ℝ := b*c-x*(d-h)
def r (b c x : ℝ) : ℝ := x*c-b^2

def openRange (b c d x h : ℝ) : Prop :=
  0<h ∧ q b c d x h ≠ 0 ∧ 4*p b c d h*r b c x < (q b c d x h)^2

lemma small {P : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 (0:ℝ), P z) :
    ∃ z, 0 < z ∧ P z := by
  have hh : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  exact (hh.and (hp.filter_mono nhdsWithin_le_nhds)).exists

lemma choose_scale (x f : ℝ → ℝ) (hx : Continuous x) (hf : Continuous f)
    (hx0 : x 0 ≠ 0) (hf0 : f 0 ≠ 0) :
    ∃ z, 0 < z ∧ x z ≠ 0 ∧ f z ≠ 0 :=
  small ((hx.continuousAt.eventually_ne hx0).and (hf.continuousAt.eventually_ne hf0))

lemma large {b c d x : ℝ} (hx : x ≠ 0) (f : ℝ → ℝ) (n : ℕ) (g : ℝ → ℝ)
    (hc : Continuous g) (ho : g 0 ≠ 0) (he : ∀ t > 0, g t = f (1/t) * t^n) :
    ∃ h, openRange b c d x h ∧ f h ≠ 0 := by
  let Q : ℝ → ℝ := fun t => (b*c-x*d)*t+x
  let M : ℝ → ℝ := fun t => 4*((b*d-c^2)*t-b)*r b c x*t
  have hQ : Continuous Q := by unfold Q; fun_prop
  have hM : Continuous M := by unfold M; fun_prop
  have hp := hM.continuousAt.eventually_lt (hQ.pow 2).continuousAt
    (x₀:=0) (by simpa [Q,M] using sq_pos_of_ne_zero hx)
  obtain ⟨t,ht,hn,hs,hg⟩ := small ((hQ.continuousAt.eventually_ne
    (show Q 0 ≠ 0 by simpa [Q] using hx)).and (hp.and (hc.continuousAt.eventually_ne ho)))
  have eq : Q t = q b c d x (1/t)*t := by unfold Q q; field_simp; ring
  have em : M t = 4*p b c d (1/t)*r b c x * t^2 := by unfold M p; field_simp; ring
  rw [eq] at hn
  change M t < Q t ^ 2 at hs
  rw [eq,em,mul_pow] at hs
  rw [he t ht] at hg
  exact ⟨1/t,⟨by positivity,left_ne_zero_of_mul hn,lt_of_mul_lt_mul_right hs (sq_nonneg t)⟩,
    left_ne_zero_of_mul hg⟩

end TransportAudit.Binary
