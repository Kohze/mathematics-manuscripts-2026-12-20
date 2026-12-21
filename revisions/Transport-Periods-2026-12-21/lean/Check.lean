import TransportAudit

/-! Inspect the transitive axiom footprint of the named results. -/

-- DyadicCore
#print axioms TransportAudit.Dyadic.subMax
#print axioms TransportAudit.Dyadic.closeNorm
#print axioms TransportAudit.Dyadic.normOfUnit
#print axioms TransportAudit.Dyadic.twoSquare
#print axioms TransportAudit.Dyadic.addBound
#print axioms TransportAudit.Dyadic.addStrict
#print axioms TransportAudit.Dyadic.subBound
#print axioms TransportAudit.Dyadic.subStrict
#print axioms TransportAudit.Dyadic.largePlus
#print axioms TransportAudit.Dyadic.largeMinus
#print axioms TransportAudit.Dyadic.normThree
#print axioms TransportAudit.Dyadic.normFour
#print axioms TransportAudit.Dyadic.prodBound
#print axioms TransportAudit.Dyadic.mulBound
#print axioms TransportAudit.Dyadic.smallMul
#print axioms TransportAudit.Dyadic.sumBound
#print axioms TransportAudit.Dyadic.sumStrict
#print axioms TransportAudit.Dyadic.unitPerturb
#print axioms TransportAudit.Dyadic.sumSquares

-- Cumulants
#print axioms TransportAudit.Dyadic.fromCentered
#print axioms TransportAudit.Dyadic.rescale
#print axioms TransportAudit.Dyadic.translate

-- DyadicBalance
#print axioms TransportAudit.Dyadic.noConstant
#print axioms TransportAudit.Dyadic.middleSmall
#print axioms TransportAudit.Dyadic.noExceptional

-- DyadicReduction
#print axioms TransportAudit.Dyadic.Same.refl
#print axioms TransportAudit.Dyadic.Same.symm
#print axioms TransportAudit.Dyadic.Same.trans
#print axioms TransportAudit.Dyadic.Same.one
#print axioms TransportAudit.Dyadic.Same.lt
#print axioms TransportAudit.Dyadic.Same.le
#print axioms TransportAudit.Dyadic.Same.add
#print axioms TransportAudit.Dyadic.Same.sub
#print axioms TransportAudit.Dyadic.Same.mul
#print axioms TransportAudit.Dyadic.Same.pow
#print axioms TransportAudit.Dyadic.Same.inv
#print axioms TransportAudit.Dyadic.Same.sum
#print axioms TransportAudit.Dyadic.Same.zero
#print axioms TransportAudit.Dyadic.unitShift

-- FourNodes
#print axioms TransportAudit.Dyadic.slopeShift
#print axioms TransportAudit.Dyadic.slopeExpand
#print axioms TransportAudit.Dyadic.outsideProduct
#print axioms TransportAudit.Dyadic.slopeNZ
#print axioms TransportAudit.Dyadic.fourInterpolate
#print axioms TransportAudit.Dyadic.lagrange0
#print axioms TransportAudit.Dyadic.lagrange1
#print axioms TransportAudit.Dyadic.lagrange2
#print axioms TransportAudit.Dyadic.reciprocalSlope

-- DyadicNodes
#print axioms TransportAudit.Dyadic.Nodes.inj
#print axioms TransportAudit.Dyadic.Nodes.shift
#print axioms TransportAudit.Dyadic.factorUnit
#print axioms TransportAudit.Dyadic.slopeUnit
#print axioms TransportAudit.Dyadic.exceptionalUnit
#print axioms TransportAudit.Dyadic.pairBound
#print axioms TransportAudit.Dyadic.offsetBound
#print axioms TransportAudit.Dyadic.exceptionalApprox
#print axioms TransportAudit.Dyadic.CloseOne.unit
#print axioms TransportAudit.Dyadic.squareApprox
#print axioms TransportAudit.Dyadic.exceptionalMoments
#print axioms TransportAudit.Dyadic.shiftedReciprocal

-- DyadicUnit
#print axioms TransportAudit.Dyadic.unitRatio
#print axioms TransportAudit.Dyadic.unitRaw
#print axioms TransportAudit.Dyadic.thirdUnit
#print axioms TransportAudit.Dyadic.secondSmall
#print axioms TransportAudit.Dyadic.constWeights

-- DyadicLocal
#print axioms TransportAudit.Dyadic.rawIdentity
#print axioms TransportAudit.Dyadic.coefficientFirst
#print axioms TransportAudit.Dyadic.coefficientSecond
#print axioms TransportAudit.Dyadic.noUnitPencil

-- DyadicPole
#print axioms TransportAudit.Dyadic.largeTotal
#print axioms TransportAudit.Dyadic.poleRaw
#print axioms TransportAudit.Dyadic.poleThird
#print axioms TransportAudit.Dyadic.poleBalance
#print axioms TransportAudit.Dyadic.noPole

-- DyadicPencil
#print axioms TransportAudit.Dyadic.divWeights
#print axioms TransportAudit.Dyadic.firstChart
#print axioms TransportAudit.Dyadic.secondChart
#print axioms TransportAudit.Dyadic.noReciprocalLine

-- DyadicContrasts
#print axioms TransportAudit.Dyadic.slopeRelation
#print axioms TransportAudit.Dyadic.exceptionalRelation
#print axioms TransportAudit.Dyadic.rowUnique
#print axioms TransportAudit.Dyadic.rowCombine
#print axioms TransportAudit.Dyadic.spanLine

-- DyadicObstruction
#print axioms TransportAudit.Dyadic.correction
#print axioms TransportAudit.Dyadic.exceptionalDiff
#print axioms TransportAudit.Dyadic.minorSquare
#print axioms TransportAudit.Dyadic.fourAtomObstruction

-- DyadicEmbedding
#print axioms TransportAudit.Dyadic.complexEmbedding
#print axioms TransportAudit.Dyadic.padicTwoSmall
#print axioms TransportAudit.Dyadic.padicRoots

-- PlasticBits
#print axioms TransportAudit.Dyadic.plasticUnit
#print axioms TransportAudit.Dyadic.plasticMinusOne
#print axioms TransportAudit.Dyadic.plasticSep
#print axioms TransportAudit.Dyadic.bitDiff
#print axioms TransportAudit.Dyadic.combinationDiff
#print axioms TransportAudit.Dyadic.powersUnit

-- PlasticSpan
#print axioms TransportAudit.Dyadic.represented.self
#print axioms TransportAudit.Dyadic.represented.add
#print axioms TransportAudit.Dyadic.represented.times
#print axioms TransportAudit.Dyadic.represented.bitmul
#print axioms TransportAudit.Dyadic.represented.monomialSum
#print axioms TransportAudit.Dyadic.integerBit
#print axioms TransportAudit.Dyadic.reduceBits
#print axioms TransportAudit.Dyadic.powersApart
#print axioms TransportAudit.Dyadic.allSeven

-- PlasticVectors
#print axioms TransportAudit.Dyadic.eigen.preserved
#print axioms TransportAudit.Dyadic.labelValue
#print axioms TransportAudit.Dyadic.eigenNodes
#print axioms TransportAudit.Dyadic.normalizeVector
#print axioms TransportAudit.Dyadic.eigen.scale

-- PlasticMinor
#print axioms TransportAudit.Dyadic.Contrast.bracket
#print axioms TransportAudit.Dyadic.smallContrast
#print axioms TransportAudit.Dyadic.zeroUnit
#print axioms TransportAudit.Dyadic.allBound
#print axioms TransportAudit.Dyadic.contrastMinor

-- PlasticAlgebra
#print axioms TransportAudit.Dyadic.eigenContrast
#print axioms TransportAudit.Dyadic.scaleSum
#print axioms TransportAudit.Dyadic.scaleForm
#print axioms TransportAudit.Dyadic.scaleNodes
#print axioms TransportAudit.Dyadic.normalizedObstruction

-- PlasticFour
#print axioms TransportAudit.Dyadic.mapCubic
#print axioms TransportAudit.Dyadic.mapEigen
#print axioms TransportAudit.Dyadic.mapTail
#print axioms TransportAudit.Dyadic.mapZeroSum
#print axioms TransportAudit.Dyadic.mapForm
#print axioms TransportAudit.Dyadic.mapCumulants
#print axioms TransportAudit.Dyadic.plasticComplex
#print axioms TransportAudit.Dyadic.plasticFour

-- FiveJet
#print axioms TransportAudit.Five.eval_add
#print axioms TransportAudit.Five.eval_neg
#print axioms TransportAudit.Five.eval_sub
#print axioms TransportAudit.Five.eval_mul
#print axioms TransportAudit.Five.eval_coord
#print axioms TransportAudit.Five.eval_scalar

-- FiveSystem
#print axioms TransportAudit.Five.eval_eq

-- FiveCertificate
#print axioms TransportAudit.Five.check0
#print axioms TransportAudit.Five.check1
#print axioms TransportAudit.Five.check2
#print axioms TransportAudit.Five.check3
#print axioms TransportAudit.Five.check4
#print axioms TransportAudit.Five.all_checked

-- FiveLinear
#print axioms TransportAudit.Five.lin_bound
#print axioms TransportAudit.Five.Valid.L_nonneg
#print axioms TransportAudit.Five.Valid.lip
#print axioms TransportAudit.Five.Valid.near
#print axioms TransportAudit.Five.Valid.add
#print axioms TransportAudit.Five.Valid.neg

-- FiveMatrix
#print axioms TransportAudit.Five.nonsingular
#print axioms TransportAudit.Five.eval_step
#print axioms TransportAudit.Five.step_iff

-- FiveProduct
#print axioms TransportAudit.Five.lin_mul
#print axioms TransportAudit.Five.Valid.mul
#print axioms TransportAudit.Five.form_valid

-- FiveContraction
#print axioms TransportAudit.Five.radius_nonneg
#print axioms TransportAudit.Five.center_step
#print axioms TransportAudit.Five.step_lip
#print axioms TransportAudit.Five.step_maps
#print axioms TransportAudit.Five.unique_root

-- FiveReal
#print axioms TransportAudit.Five.sum_five
#print axioms TransportAudit.Five.prob_sum
#print axioms TransportAudit.Five.feasible
#print axioms TransportAudit.Five.prob_positive
#print axioms TransportAudit.Five.central_eq
#print axioms TransportAudit.Five.moment_equations

-- FiveCovariance
#print axioms TransportAudit.Five.det_cov
#print axioms TransportAudit.Five.det_positive
#print axioms TransportAudit.Five.cov_adj
#print axioms TransportAudit.Five.adj_symm
#print axioms TransportAudit.Five.qform_inv

-- FiveAngle
#print axioms TransportAudit.Five.metric_system
#print axioms TransportAudit.Five.vec_expand
#print axioms TransportAudit.Five.pair_expand
#print axioms TransportAudit.Five.pair_symm
#print axioms TransportAudit.Five.pair_cast
#print axioms TransportAudit.Five.z_split
#print axioms TransportAudit.Five.angle

-- FiveRoots
#print axioms TransportAudit.Five.primal
#print axioms TransportAudit.Five.dual
#print axioms TransportAudit.Five.plastic_lower
#print axioms TransportAudit.Five.plastic_pair

-- FiveLaw
#print axioms TransportAudit.Five.observed
#print axioms TransportAudit.Five.lifted_cov
#print axioms TransportAudit.Five.distinct
#print axioms TransportAudit.Five.variance_pos

-- PlasticFive
#print axioms TransportAudit.Five.complex_cov
#print axioms TransportAudit.Five.plasticFive

-- UnitBounds
#print axioms TransportAudit.Five.cubic_lower
#print axioms TransportAudit.Five.plastic_min
#print axioms TransportAudit.Five.quadratic_lower
#print axioms TransportAudit.Five.golden_min
