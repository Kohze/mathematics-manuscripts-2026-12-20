import TransportAudit

/-! Inspect the transitive axiom footprint of the named results. -/

-- Allocation
#print axioms TransportAudit.Allocation.feasible
#print axioms TransportAudit.Allocation.cut_measurable
#print axioms TransportAudit.Allocation.cut_bounded
#print axioms TransportAudit.Allocation.cut_sq
#print axioms TransportAudit.Allocation.mass_limit
#print axioms TransportAudit.Allocation.scaled_finite
#print axioms TransportAudit.Allocation.conditional_pairing
#print axioms TransportAudit.Allocation.mass_finite
#print axioms TransportAudit.Allocation.base_finite
#print axioms TransportAudit.Allocation.base_value
#print axioms TransportAudit.Allocation.mean_value

-- Budget
#print axioms TransportAudit.Budget.inject
#print axioms TransportAudit.Budget.lands
#print axioms TransportAudit.Budget.charge_bound
#print axioms TransportAudit.Budget.uniform_witness

-- Conjugate
#print axioms TransportAudit.Conjugate.escape
#print axioms TransportAudit.Conjugate.upper
#print axioms TransportAudit.Conjugate.control
#print axioms TransportAudit.Conjugate.parabola
#print axioms TransportAudit.Conjugate.small_time
#print axioms TransportAudit.Conjugate.limit

-- Cutoff
#print axioms TransportAudit.Cutoff.productDerivative
#print axioms TransportAudit.Cutoff.product_error
#print axioms TransportAudit.Cutoff.global_witness

-- Delayed
#print axioms TransportAudit.Delayed.step
#print axioms TransportAudit.Delayed.remainder
#print axioms TransportAudit.Delayed.convex_bound
#print axioms TransportAudit.Delayed.weight_nonneg
#print axioms TransportAudit.Delayed.weight_le_one
#print axioms TransportAudit.Delayed.weight_anti
#print axioms TransportAudit.Delayed.grow
#print axioms TransportAudit.Delayed.delayed_bound
#print axioms TransportAudit.Delayed.plateau

-- Derivative
#print axioms TransportAudit.Derivative.forward
#print axioms TransportAudit.Derivative.backward
#print axioms TransportAudit.Derivative.slope_value
#print axioms TransportAudit.Derivative.baseline
#print axioms TransportAudit.Derivative.split_derivative
#print axioms TransportAudit.Derivative.split_improves

-- Envelope
#print axioms TransportAudit.Envelope.dual_countable
#print axioms TransportAudit.Envelope.dual_measurable
#print axioms TransportAudit.Envelope.cap
#print axioms TransportAudit.Envelope.estimates
#print axioms TransportAudit.Envelope.dominated

-- EqualAxes
#print axioms TransportAudit.EqualAxes.tangent
#print axioms TransportAudit.EqualAxes.conditional
#print axioms TransportAudit.EqualAxes.rational
#print axioms TransportAudit.EqualAxes.endpoints

-- Harmonic
#print axioms TransportAudit.Harmonic.inv_pos
#print axioms TransportAudit.Harmonic.opt_id
#print axioms TransportAudit.Harmonic.opt_feasible
#print axioms TransportAudit.Harmonic.opt_price
#print axioms TransportAudit.Harmonic.square
#print axioms TransportAudit.Harmonic.lower
#print axioms TransportAudit.Harmonic.minimum
#print axioms TransportAudit.Harmonic.unique
#print axioms TransportAudit.Harmonic.unit_feasible
#print axioms TransportAudit.Harmonic.strict

-- Hessian
#print axioms TransportAudit.Hessian.at_perp
#print axioms TransportAudit.Hessian.transverse
#print axioms TransportAudit.Hessian.two_points
#print axioms TransportAudit.Hessian.obstruction

-- Lag
#print axioms TransportAudit.Lag.shifted
#print axioms TransportAudit.Lag.diagonal
#print axioms TransportAudit.Lag.tail
#print axioms TransportAudit.Lag.geometric_summable
#print axioms TransportAudit.Lag.uniform_tail

-- Laplace
#print axioms TransportAudit.Laplace.radius_pos
#print axioms TransportAudit.Laplace.radius_sq
#print axioms TransportAudit.Laplace.rationalize
#print axioms TransportAudit.Laplace.difference
#print axioms TransportAudit.Laplace.strict
#print axioms TransportAudit.Laplace.smaller_first

-- Split
#print axioms TransportAudit.Split.local_limit
#print axioms TransportAudit.Split.trial_bound
#print axioms TransportAudit.Split.expansion
#print axioms TransportAudit.Split.derivative
#print axioms TransportAudit.Split.improvement

-- Variation
#print axioms TransportAudit.Variation.dominated_convergence
#print axioms TransportAudit.Variation.upper_mean
#print axioms TransportAudit.Variation.lower_mean
#print axioms TransportAudit.Variation.trial_mem
#print axioms TransportAudit.Variation.dual_estimate
#print axioms TransportAudit.Variation.first_variation
#print axioms TransportAudit.Variation.cheaper
