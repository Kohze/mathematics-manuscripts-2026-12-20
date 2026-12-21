import TransportAudit

/-! Inspect the transitive axiom footprint of the named results. -/

-- Arrays
#print axioms TransportAudit.Arrays.interpolation
#print axioms TransportAudit.Arrays.absorb
#print axioms TransportAudit.Arrays.expand
#print axioms TransportAudit.Arrays.quartic
#print axioms TransportAudit.Arrays.strictGain

-- Atoms
#print axioms TransportAudit.Spectrum.bump_mem
#print axioms TransportAudit.Spectrum.Data.bound
#print axioms TransportAudit.Spectrum.Data.recursion
#print axioms TransportAudit.Spectrum.lift_moments
#print axioms TransportAudit.Spectrum.Data.isolate
#print axioms TransportAudit.Spectrum.identify

-- Attainment
#print axioms TransportAudit.Reference.simple_endpoint
#print axioms TransportAudit.Reference.even_potential
#print axioms TransportAudit.Reference.potential_increment
#print axioms TransportAudit.Reference.flipped_endpoint
#print axioms TransportAudit.Reference.attainment

-- Axis
#print axioms TransportAudit.Support.posSecond
#print axioms TransportAudit.Support.residualZero
#print axioms TransportAudit.Support.residualMem
#print axioms TransportAudit.Support.axisFromResidual

-- Cell
#print axioms TransportAudit.Cell.translate
#print axioms TransportAudit.Cell.split

-- Endpoints
#print axioms TransportAudit.Ordered.weight_pow
#print axioms TransportAudit.Ordered.bell_pow4
#print axioms TransportAudit.Ordered.weight_mean
#print axioms TransportAudit.Ordered.weight_int
#print axioms TransportAudit.Ordered.bellWitness
#print axioms TransportAudit.Ordered.bellF
#print axioms TransportAudit.Ordered.bellM
#print axioms TransportAudit.Ordered.endpoints

-- Flow
#print axioms TransportAudit.Spectrum.revertZoom
#print axioms TransportAudit.Spectrum.zoomBack
#print axioms TransportAudit.Spectrum.zoom_mem
#print axioms TransportAudit.Spectrum.flow_regular
#print axioms TransportAudit.Spectrum.flow_profile
#print axioms TransportAudit.Spectrum.symmetry

-- Frames
#print axioms TransportAudit.Frames.initial
#print axioms TransportAudit.Frames.reversed
#print axioms TransportAudit.Frames.left
#print axioms TransportAudit.Frames.right
#print axioms TransportAudit.Frames.advance
#print axioms TransportAudit.Frames.testLinear
#print axioms TransportAudit.Frames.obstruction
#print axioms TransportAudit.Frames.allFrames
#print axioms TransportAudit.Frames.oddStep
#print axioms TransportAudit.Frames.parity
#print axioms TransportAudit.Frames.halfObstruction
#print axioms TransportAudit.Frames.integralGap
#print axioms TransportAudit.Frames.slope

-- Golden
#print axioms TransportAudit.Spectrum.product
#print axioms TransportAudit.Spectrum.coord_nonzero
#print axioms TransportAudit.Spectrum.goldenStrong
#print axioms TransportAudit.Spectrum.goldenRank
#print axioms TransportAudit.Spectrum.step
#print axioms TransportAudit.Spectrum.goldenFlip
#print axioms TransportAudit.Spectrum.goldenPeriod
#print axioms TransportAudit.Spectrum.sharpPeriod

-- Hinge
#print axioms TransportAudit.Reference.pos_deriv
#print axioms TransportAudit.Reference.onLine
#print axioms TransportAudit.Reference.gradient_deriv
#print axioms TransportAudit.Reference.outside_diff
#print axioms TransportAudit.Reference.lip_gradient

-- Infimum
#print axioms TransportAudit.Reference.passInf
#print axioms TransportAudit.Reference.sharpInf

-- Lifting
#print axioms TransportAudit.Reference.measurable_change
#print axioms TransportAudit.Reference.push
#print axioms TransportAudit.Reference.liftPlan

-- Lower
#print axioms TransportAudit.Ordered.tradeoff
#print axioms TransportAudit.Ordered.excess
#print axioms TransportAudit.Ordered.trialUpper

-- Normal
#print axioms TransportAudit.Arrays.normalMoment
#print axioms TransportAudit.Arrays.normalIntegrable
#print axioms TransportAudit.Arrays.integralExtension
#print axioms TransportAudit.Arrays.costIntegrable
#print axioms TransportAudit.Arrays.gaussianQuartic
#print axioms TransportAudit.Arrays.gaussianGain

-- Ordered
#print axioms TransportAudit.Ordered.y4
#print axioms TransportAudit.Ordered.fourthY
#print axioms TransportAudit.Ordered.mixInt
#print axioms TransportAudit.Ordered.price_formula
#print axioms TransportAudit.Ordered.tangent

-- Packing
#print axioms TransportAudit.Spectrum.decay_sum
#print axioms TransportAudit.Spectrum.floor_close
#print axioms TransportAudit.Spectrum.floor_bound
#print axioms TransportAudit.Spectrum.gaussian_bound
#print axioms TransportAudit.Spectrum.majorant
#print axioms TransportAudit.Spectrum.box_inj
#print axioms TransportAudit.Spectrum.regular

-- Pairs
#print axioms TransportAudit.Reference.pair_map
#print axioms TransportAudit.Reference.pair_integrable
#print axioms TransportAudit.Reference.pair_integral
#print axioms TransportAudit.Reference.pair_ae
#print axioms TransportAudit.Reference.pair_L2
#print axioms TransportAudit.Reference.paired
#print axioms TransportAudit.Reference.pair_distance
#print axioms TransportAudit.Reference.samePoint
#print axioms TransportAudit.Reference.radii

-- Pentagon
#print axioms TransportAudit.Pentagon.injective

-- Period
#print axioms TransportAudit.Spectrum.trace
#print axioms TransportAudit.Spectrum.goldenBound
#print axioms TransportAudit.Spectrum.periodBound

-- Planar
#print axioms TransportAudit.Spectrum.flip_flip
#print axioms TransportAudit.Spectrum.flip_neg
#print axioms TransportAudit.Spectrum.flip_add
#print axioms TransportAudit.Spectrum.sameHeight
#print axioms TransportAudit.Spectrum.nonzeroX
#print axioms TransportAudit.Spectrum.height_of_atom
#print axioms TransportAudit.Spectrum.sample
#print axioms TransportAudit.Spectrum.positiveMatch
#print axioms TransportAudit.Spectrum.cover
#print axioms TransportAudit.Spectrum.uniformSigns
#print axioms TransportAudit.Spectrum.rigidity

-- Quadratic
#print axioms TransportAudit.Reference.rms_sq
#print axioms TransportAudit.Reference.rms_eq
#print axioms TransportAudit.Reference.rms_triangle
#print axioms TransportAudit.Reference.sq_integrable
#print axioms TransportAudit.Reference.integrateTaylor

-- Range
#print axioms TransportAudit.Reference.middle
#print axioms TransportAudit.Reference.extension
#print axioms TransportAudit.Reference.exactRange

-- Reference
#print axioms TransportAudit.Reference.envelope
#print axioms TransportAudit.Reference.sharp

-- Sharp
#print axioms TransportAudit.Reference.sharpReference
#print axioms TransportAudit.Reference.referenceBound

-- StrictOrder
#print axioms TransportAudit.Ordered.nonempty
#print axioms TransportAudit.Ordered.lower
#print axioms TransportAudit.Ordered.upper
#print axioms TransportAudit.Ordered.gap
#print axioms TransportAudit.Ordered.strictOrder

-- Support
#print axioms TransportAudit.Support.onto
#print axioms TransportAudit.Support.rankIdentity
#print axioms TransportAudit.Support.count
#print axioms TransportAudit.Support.onePattern
#print axioms TransportAudit.Support.mixedMem
#print axioms TransportAudit.Support.minor
#print axioms TransportAudit.Support.noMixed

-- Taylor
#print axioms TransportAudit.Reference.pointwise

-- ThreePoint
#print axioms TransportAudit.Spectrum.threePoint

-- Threshold
#print axioms TransportAudit.Support.axesOnly
#print axioms TransportAudit.Support.higher
#print axioms TransportAudit.Support.period

-- Trial
#print axioms TransportAudit.Ordered.admissible
#print axioms TransportAudit.Ordered.fourth_trial
#print axioms TransportAudit.Ordered.mixed_trial
#print axioms TransportAudit.Ordered.poly_exp
#print axioms TransportAudit.Ordered.polyWitness
#print axioms TransportAudit.Ordered.polyF
#print axioms TransportAudit.Ordered.polyM

-- Triple
#print axioms TransportAudit.Support.another
#print axioms TransportAudit.Support.noTriple

-- Wasserstein
#print axioms TransportAudit.Reference.commonRange
#print axioms TransportAudit.Reference.wassersteinTaylor

-- Weight
#print axioms TransportAudit.Ordered.weightedIntegrable
#print axioms TransportAudit.Ordered.scaled
