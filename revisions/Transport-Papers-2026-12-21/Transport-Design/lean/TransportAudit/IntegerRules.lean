import TransportAudit.TriMoments

noncomputable section
namespace TransportAudit.Examples

def avgFive (F : ℝ → ℝ → ℝ) : ℝ :=
    (84 * F 3 3 +
      84 * F (-3) 3 +
      81 * F 2 (-7) +
      81 * F (-2) (-7) +
      70 * F 0 9) / 400

set_option maxHeartbeats 1500000 in
lemma momentsFive :
    avgFive (fun _ _ => 1) = 1 ∧
    avgFive (fun x _ => x^1) = 0 ∧
    avgFive (fun _ y => y^1) = 0 ∧
    avgFive (fun x _ => x^2) = (27/5) ∧
    avgFive (fun x y => x^1 * y^1) = 0 ∧
    avgFive (fun _ y => y^2) = (189/5) ∧
    avgFive (fun x _ => x^3) = 0 ∧
    avgFive (fun x y => x^2 * y^1) = 0 ∧
    avgFive (fun x y => x^1 * y^2) = 0 ∧
    avgFive (fun _ y => y^3) = 0 := by
  norm_num [avgFive]

def jetsFive (a b c d e x y : ℝ) : ℝ :=
  let S : ℝ := 27/5
  let T : ℝ := 189/5
  a + b*(x^3-3*S*x) + c*(x^2-S)*y + d*x*(y^2-T) + e*(y^3-3*T*y)

set_option maxHeartbeats 4000000 in
lemma regularFive (a b c d e : ℝ)
    (h0 : jetsFive a b c d e 3 3 = 0)
    (h1 : jetsFive a b c d e (-3) 3 = 0)
    (h2 : jetsFive a b c d e 2 (-7) = 0)
    (h3 : jetsFive a b c d e (-2) (-7) = 0)
    (h4 : jetsFive a b c d e 0 9 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  norm_num [jetsFive] at h0 h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

def avgTen (F : ℝ → ℝ → ℝ) : ℝ :=
    (1 * F 5 (-3) +
      1 * F (-5) (-3) +
      48 * F 0 (-3) +
      125 * F 1 (-1) +
      125 * F (-1) (-1) +
      200 * F 1 0 +
      200 * F (-1) 0 +
      25 * F 2 2 +
      25 * F (-2) 2 +
      150 * F 0 2) / 900

set_option maxHeartbeats 1500000 in
lemma momentsTen :
    avgTen (fun _ _ => 1) = 1 ∧
    avgTen (fun x _ => x^1) = 0 ∧
    avgTen (fun _ y => y^1) = 0 ∧
    avgTen (fun x _ => x^2) = (1) ∧
    avgTen (fun x y => x^1 * y^1) = 0 ∧
    avgTen (fun _ y => y^2) = (5/3) ∧
    avgTen (fun x _ => x^3) = 0 ∧
    avgTen (fun x y => x^2 * y^1) = 0 ∧
    avgTen (fun x y => x^1 * y^2) = 0 ∧
    avgTen (fun _ y => y^3) = 0 ∧
    avgTen (fun x _ => x^4) = 3 ∧
    avgTen (fun x y => x^3 * y^1) = 0 ∧
    avgTen (fun x y => x^2 * y^2) = 5/3 ∧
    avgTen (fun x y => x^1 * y^3) = 0 ∧
    avgTen (fun _ y => y^4) = 25/3 := by
  norm_num [avgTen]

def jetsTen (a b c d e f g h i j x y : ℝ) : ℝ :=
  let S : ℝ := 1
  let T : ℝ := 5/3
  a + b*(x^3-3*S*x) + c*(x^2-S)*y + d*x*(y^2-T) + e*(y^3-3*T*y) +
    f*(x^4-6*S*x^2+3*S^2) + g*(x^3-3*S*x)*y + h*(x^2-S)*(y^2-T) +
    i*x*(y^3-3*T*y) + j*(y^4-6*T*y^2+3*T^2)

set_option maxHeartbeats 4000000 in
lemma regularTen (a b c d e f g h i j : ℝ)
    (h0 : jetsTen a b c d e f g h i j 5 (-3) = 0)
    (h1 : jetsTen a b c d e f g h i j (-5) (-3) = 0)
    (h2 : jetsTen a b c d e f g h i j 0 (-3) = 0)
    (h3 : jetsTen a b c d e f g h i j 1 (-1) = 0)
    (h4 : jetsTen a b c d e f g h i j (-1) (-1) = 0)
    (h5 : jetsTen a b c d e f g h i j 1 0 = 0)
    (h6 : jetsTen a b c d e f g h i j (-1) 0 = 0)
    (h7 : jetsTen a b c d e f g h i j 2 2 = 0)
    (h8 : jetsTen a b c d e f g h i j (-2) 2 = 0)
    (h9 : jetsTen a b c d e f g h i j 0 2 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 ∧ h=0 ∧ i=0 ∧ j=0 := by
  norm_num [jetsTen] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end TransportAudit.Examples
