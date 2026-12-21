import TransportAudit

/-! Inspect the transitive axiom footprint of the named results. -/

-- Transverse
#print axioms TransportAudit.Transverse.zetaSum
#print axioms TransportAudit.Transverse.zetaPos
#print axioms TransportAudit.Transverse.termNN
#print axioms TransportAudit.Transverse.termSum
#print axioms TransportAudit.Transverse.gaussianPower
#print axioms TransportAudit.Transverse.termIntegral
#print axioms TransportAudit.Transverse.termIntegrable
#print axioms TransportAudit.Transverse.energyIntegral
#print axioms TransportAudit.Transverse.planarConstant

-- ThetaCore
#print axioms TransportAudit.Theta.one_le_v
#print axioms TransportAudit.Theta.vpos
#print axioms TransportAudit.Theta.vge
#print axioms TransportAudit.Theta.gpos
#print axioms TransportAudit.Theta.fpos
#print axioms TransportAudit.Theta.f_le_g
#print axioms TransportAudit.Theta.g_zero
#print axioms TransportAudit.Theta.f_zero
#print axioms TransportAudit.Theta.g_anti
#print axioms TransportAudit.Theta.geom_bound
#print axioms TransportAudit.Theta.geom_sum
#print axioms TransportAudit.Theta.g_sum
#print axioms TransportAudit.Theta.f_bound
#print axioms TransportAudit.Theta.basel
#print axioms TransportAudit.Theta.f_sum
#print axioms TransportAudit.Theta.Spos
#print axioms TransportAudit.Theta.Tpos
#print axioms TransportAudit.Theta.SleT

-- ThetaDerivative
#print axioms TransportAudit.Theta.continuousS
#print axioms TransportAudit.Theta.hasDerivS
#print axioms TransportAudit.Theta.Sstart
#print axioms TransportAudit.Theta.SoddStart

-- ThetaPoisson
#print axioms TransportAudit.Theta.thetaInt
#print axioms TransportAudit.Theta.poisson
#print axioms TransportAudit.Theta.oddSplit
#print axioms TransportAudit.Theta.poissonOdd

-- ThetaError
#print axioms TransportAudit.Theta.firstT
#print axioms TransportAudit.Theta.Ttail
#print axioms TransportAudit.Theta.Tlarge
#print axioms TransportAudit.Theta.oddErrorPos
#print axioms TransportAudit.Theta.expThreeQuarters
#print axioms TransportAudit.Theta.expShort
#print axioms TransportAudit.Theta.expLong
#print axioms TransportAudit.Theta.expScale
#print axioms TransportAudit.Theta.expErr
#print axioms TransportAudit.Theta.scaleT
#print axioms TransportAudit.Theta.scaleTall

-- ThetaSlope
#print axioms TransportAudit.Theta.e2sum
#print axioms TransportAudit.Theta.nsum
#print axioms TransportAudit.Theta.hasDerivT
#print axioms TransportAudit.Theta.oneStep
#print axioms TransportAudit.Theta.telescoping
#print axioms TransportAudit.Theta.qderiv
#print axioms TransportAudit.Theta.posDeriv
#print axioms TransportAudit.Theta.qStrict
#print axioms TransportAudit.Theta.L₂strict
#print axioms TransportAudit.Theta.L₁strict

-- ThetaEnvelope
#print axioms TransportAudit.Theta.Zstart
#print axioms TransportAudit.Theta.Zpos
#print axioms TransportAudit.Theta.Zderiv
#print axioms TransportAudit.Theta.Zcontinuity
#print axioms TransportAudit.Theta.Yfull
#print axioms TransportAudit.Theta.Yodd
#print axioms TransportAudit.Theta.tbound
#print axioms TransportAudit.Theta.YfullBounds
#print axioms TransportAudit.Theta.YoddBounds

-- ThetaLarge
#print axioms TransportAudit.Theta.firstS
#print axioms TransportAudit.Theta.Ttail1
#print axioms TransportAudit.Theta.expLargeBound
#print axioms TransportAudit.Theta.tailExponent
#print axioms TransportAudit.Theta.T1Bound
#print axioms TransportAudit.Theta.T2Bound
#print axioms TransportAudit.Theta.lowerExtra
#print axioms TransportAudit.Theta.L₁ge
#print axioms TransportAudit.Theta.L₂ge
#print axioms TransportAudit.Theta.largeComparison

-- ThetaIntegral
#print axioms TransportAudit.Theta.zBarrier
#print axioms TransportAudit.Theta.zBarrierBelow
#print axioms TransportAudit.Theta.ZfullBounds
#print axioms TransportAudit.Theta.ZoddBounds

-- ThetaRational
#print axioms TransportAudit.Theta.rootPiInterval
#print axioms TransportAudit.Theta.rootTwoInterval
#print axioms TransportAudit.Theta.rrInterval
#print axioms TransportAudit.Theta.aaInterval
#print axioms TransportAudit.Theta.bbInterval
#print axioms TransportAudit.Theta.ccInterval
#print axioms TransportAudit.Theta.jScaled
#print axioms TransportAudit.Theta.aaPos
#print axioms TransportAudit.Theta.bbPos
#print axioms TransportAudit.Theta.ccPos
#print axioms TransportAudit.Theta.firstMargin
#print axioms TransportAudit.Theta.secondMargin
#print axioms TransportAudit.Theta.denomPos

-- ThetaFractions
#print axioms TransportAudit.Theta.evenXY
#print axioms TransportAudit.Theta.oddXY
#print axioms TransportAudit.Theta.oddNormal
#print axioms TransportAudit.Theta.posOne
#print axioms TransportAudit.Theta.posFull
#print axioms TransportAudit.Theta.posScaled
#print axioms TransportAudit.Theta.boundOdd
#print axioms TransportAudit.Theta.boundScaled
#print axioms TransportAudit.Theta.boundFullLow
#print axioms TransportAudit.Theta.boundFullHigh
#print axioms TransportAudit.Theta.boundOddLow

-- NineEighths
#print axioms TransportAudit.Theta.smallComparison
#print axioms TransportAudit.Theta.quotientComparison
#print axioms TransportAudit.Theta.nineEighths

-- ThetaLimits
#print axioms TransportAudit.Theta.smallT
#print axioms TransportAudit.Theta.limitOdd
#print axioms TransportAudit.Theta.limitFull
#print axioms TransportAudit.Theta.infinityFull

-- ThetaInverse
#print axioms TransportAudit.Theta.evenSmall
#print axioms TransportAudit.Theta.fullLevel
#print axioms TransportAudit.Theta.oddLevel
#print axioms TransportAudit.Theta.rootExists
#print axioms TransportAudit.Theta.rootSpec
#print axioms TransportAudit.Theta.recordRatio
#print axioms TransportAudit.Theta.rtZero
#print axioms TransportAudit.Theta.rtInfinity

-- ThetaSharp
#print axioms TransportAudit.Theta.sqrtRight
#print axioms TransportAudit.Theta.limitAtRoot
#print axioms TransportAudit.Theta.constantSquare
#print axioms TransportAudit.Theta.upperSharp
#print axioms TransportAudit.Theta.infinityOdd
#print axioms TransportAudit.Theta.lowerSharp

-- ThetaPeak
#print axioms TransportAudit.Theta.objectiveDeriv
#print axioms TransportAudit.Theta.objectiveMax
#print axioms TransportAudit.Theta.centerExp
#print axioms TransportAudit.Theta.objectiveOne
#print axioms TransportAudit.Theta.objectiveTwo
#print axioms TransportAudit.Theta.peakOne
#print axioms TransportAudit.Theta.peakTwo
#print axioms TransportAudit.Theta.peakRatio
#print axioms TransportAudit.Theta.ratio_eq
#print axioms TransportAudit.Theta.fixedCodimension
#print axioms TransportAudit.Theta.fixedDimension
