import TransportAudit.FiveContraction

noncomputable section
namespace TransportAudit.Five

def prob (x : Point) : Point := ![pZero 1 x, x 0, x 1, x 2, x 3]
def nodes (r : ℝ) : Point := ![0, r*r, r, r*r-1, -(r*r)]
def mean (p a : Point) : ℝ := ∑ i, p i * a i
def moment (p a : Point) (j : ℕ) : ℝ := ∑ i, p i * (a i - mean p a)^j

lemma sum_five (v : Point) : ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 := by
  simp only [I, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

lemma prob_sum (x : Point) : ∑ i, prob x i = 1 := by
  rw [sum_five]
  change pZero 1 x + x 0 + x 1 + x 2 + x 3 = 1
  unfold pZero
  ring

lemma feasible {x : Point} (hx : x ∈ cube center radius) :
    0 < pZero 1 x ∧ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧ 1 < x 4 := by
  have h (i : I) := (dist_le_pi_dist x (asReal center) i).trans (Metric.mem_closedBall.mp hx)
  simp only [Real.dist_eq, asReal, abs_le] at h
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  change -(radius : ℝ) ≤ x 0 - ((202181881531413958 / 10^18 : ℚ) : ℝ) ∧
    x 0 - ((202181881531413958 / 10^18 : ℚ) : ℝ) ≤ (radius : ℝ) at a
  change -(radius : ℝ) ≤ x 1 - ((80522624771727072 / 10^18 : ℚ) : ℝ) ∧
    x 1 - ((80522624771727072 / 10^18 : ℚ) : ℝ) ≤ (radius : ℝ) at b
  change -(radius : ℝ) ≤ x 2 - ((140173865576596807 / 10^18 : ℚ) : ℝ) ∧
    x 2 - ((140173865576596807 / 10^18 : ℚ) : ℝ) ≤ (radius : ℝ) at c
  change -(radius : ℝ) ≤ x 3 - ((30648228542184191 / 10^18 : ℚ) : ℝ) ∧
    x 3 - ((30648228542184191 / 10^18 : ℚ) : ℝ) ≤ (radius : ℝ) at d
  change -(radius : ℝ) ≤ x 4 - ((1324717957244746026 / 10^18 : ℚ) : ℝ) ∧
    x 4 - ((1324717957244746026 / 10^18 : ℚ) : ℝ) ≤ (radius : ℝ) at e
  norm_num [radius] at a b c d e
  unfold pZero
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d,e]

lemma prob_positive {x : Point} (hx : x ∈ cube center radius) (i : I) : 0 < prob x i := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := feasible hx
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma central_eq (x : Point) (j : ℕ) :
    central 1 x (fun a => a^j) = moment (prob x) (nodes (x 4)) j := by
  unfold moment mean
  rw [sum_five (fun i => prob x i * nodes (x 4) i)]
  change _ = ∑ i, prob x i * (nodes (x 4) i -
    (pZero 1 x * 0 + x 0 * (x 4*x 4) + x 1 * x 4 + x 2 * (x 4*x 4-1) +
      x 3 * (-(x 4*x 4))))^j
  rw [mul_zero, zero_add, sum_five]
  simp only [central]
  rw [show nodes (x 4) 0 = 0 from rfl, zero_sub]
  rfl

lemma moment_equations {x : Point} (hx : system x = 0) :
    moment (prob x) (nodes (x 4)) 3 = 0 ∧
    moment (prob x) (nodes (x 4)) 4 = 3 * (moment (prob x) (nodes (x 4)) 2)^2 ∧
    x 4 ^ 3 = x 4 + 1 := by
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  have h4 := congrFun hx 4
  change central ((1 : ℚ) : ℝ) x (fun t => t*t*t) = 0 at h0
  change central ((1 : ℚ) : ℝ) x (fun t => t*t*(t*t)) - ((3 : ℚ) : ℝ) *
    (central ((1 : ℚ) : ℝ) x (fun t => t*t) * central ((1 : ℚ) : ℝ) x (fun t => t*t)) = 0 at h1
  change x 4*x 4*x 4 - x 4 - ((1 : ℚ) : ℝ) = 0 at h4
  rw [Rat.cast_one, show (fun t : ℝ => t*t*t) = (fun t => t^3) by funext t; ring,
    central_eq] at h0
  rw [Rat.cast_one, Rat.cast_ofNat, show (fun t : ℝ => t*t*(t*t)) = (fun t => t^4)
      by funext t; ring, show (fun t : ℝ => t*t) = (fun t => t^2) by funext t; ring,
    central_eq, central_eq, ← sq] at h1
  rw [Rat.cast_one] at h4
  exact ⟨h0, sub_eq_zero.mp h1, by linarith only [h4]⟩

end TransportAudit.Five
