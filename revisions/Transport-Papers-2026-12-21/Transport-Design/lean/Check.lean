import TransportAudit

/-! Inspect the transitive axiom footprint of the named results. -/

-- GridDelta
#print axioms TransportAudit.Grid.step_zero
#print axioms TransportAudit.Grid.step_same
#print axioms TransportAudit.Grid.step_comm
#print axioms TransportAudit.Grid.delta_lin
#print axioms TransportAudit.Grid.delta_shift
#print axioms TransportAudit.Grid.delta_diff
#print axioms TransportAudit.Grid.delta_sq

-- GridBox
#print axioms TransportAudit.Grid.delta_collect
#print axioms TransportAudit.Grid.box_shift
#print axioms TransportAudit.Grid.box_diff
#print axioms TransportAudit.Grid.telescope
#print axioms TransportAudit.Grid.box_delta

-- GridVariation
#print axioms TransportAudit.Grid.closed
#print axioms TransportAudit.Grid.varying_edge
#print axioms TransportAudit.Grid.child_vertex
#print axioms TransportAudit.Grid.varies

-- GridFaces
#print axioms TransportAudit.Grid.box_witness
#print axioms TransportAudit.Grid.box_zero
#print axioms TransportAudit.Grid.box_mul
#print axioms TransportAudit.Grid.face_cup
#print axioms TransportAudit.Grid.delta_null

-- GridDegree
#print axioms TransportAudit.Grid.degree
#print axioms TransportAudit.Grid.full_cell

-- GridCover
#print axioms TransportAudit.Grid.pt_mem
#print axioms TransportAudit.Grid.grid_close
#print axioms TransportAudit.Grid.colored_cover

-- GridWeights
#print axioms TransportAudit.Grid.clip_mem
#print axioms TransportAudit.Grid.clip_on
#print axioms TransportAudit.Grid.clip_cont
#print axioms TransportAudit.Grid.region_open
#print axioms TransportAudit.Grid.region_active
#print axioms TransportAudit.Grid.region_eq

-- GridReduction
#print axioms TransportAudit.Grid.support_reduction

-- GridMass
#print axioms TransportAudit.Grid.good_bad
#print axioms TransportAudit.Grid.second_bound

-- GridMarks
#print axioms TransportAudit.Grid.mark_twice
#print axioms TransportAudit.Grid.geom_marks

-- GridRow
#print axioms TransportAudit.Grid.normSq_nonneg
#print axioms TransportAudit.Grid.coord_sq
#print axioms TransportAudit.Grid.trace_iso
#print axioms TransportAudit.Grid.row_bound
#print axioms TransportAudit.Grid.height_bound

-- GridCubature
#print axioms TransportAudit.Grid.cubature

-- GridTranslate
#print axioms TransportAudit.Grid.near_site
#print axioms TransportAudit.Grid.translations

-- TriCubic
#print axioms TransportAudit.Three.disc_pos
#print axioms TransportAudit.Three.discriminant
#print axioms TransportAudit.Three.odd_root
#print axioms TransportAudit.Three.one_root
#print axioms TransportAudit.Three.variance_pos
#print axioms TransportAudit.Three.shift_nodes

-- TriMoments
#print axioms TransportAudit.Three.rotate
#print axioms TransportAudit.Three.necessity
#print axioms TransportAudit.Three.sufficiency
#print axioms TransportAudit.Three.weight_identity
#print axioms TransportAudit.Three.positive
#print axioms TransportAudit.Three.identify
#print axioms TransportAudit.Three.rule

-- TriVolume
#print axioms TransportAudit.Three.product
#print axioms TransportAudit.Three.exact_disc
#print axioms TransportAudit.Three.maximum
#print axioms TransportAudit.Three.equality
#print axioms TransportAudit.Three.progression

-- TriCertified
#print axioms TransportAudit.Three.root_data
#print axioms TransportAudit.Three.same_nodes
#print axioms TransportAudit.Three.centered
#print axioms TransportAudit.Three.three_sites

-- BinaryScale
#print axioms TransportAudit.Binary.small
#print axioms TransportAudit.Binary.choose_scale
#print axioms TransportAudit.Binary.large

-- BinaryDegree
#print axioms TransportAudit.Binary.degree_three
#print axioms TransportAudit.Binary.degree_two

-- BinaryEntries
#print axioms TransportAudit.Binary.Xnz
#print axioms TransportAudit.Binary.scaled
#print axioms TransportAudit.Binary.factored
#print axioms TransportAudit.Binary.start
#print axioms TransportAudit.Binary.start0
#print axioms TransportAudit.Binary.scaled2
#print axioms TransportAudit.Binary.factored2
#print axioms TransportAudit.Binary.start2
#print axioms TransportAudit.Binary.start20

-- BinaryCertified
#print axioms TransportAudit.Binary.choose_L
#print axioms TransportAudit.Binary.choose_M
#print axioms TransportAudit.Binary.binary

-- BinaryRoots
#print axioms TransportAudit.Binary.Pair.coeffs
#print axioms TransportAudit.Binary.vertical
#print axioms TransportAudit.Binary.horizontal
#print axioms TransportAudit.Binary.split_cubes

-- BinaryBasis
#print axioms TransportAudit.Binary.linear_two
#print axioms TransportAudit.Binary.basis
#print axioms TransportAudit.Binary.planar

-- RiskSample
#print axioms TransportAudit.Risk.const_sample
#print axioms TransportAudit.Risk.add_sample
#print axioms TransportAudit.Risk.mono
#print axioms TransportAudit.Risk.nonneg
#print axioms TransportAudit.Risk.product_lower

-- RiskRange
#print axioms TransportAudit.Risk.lower
#print axioms TransportAudit.Risk.upper
#print axioms TransportAudit.Risk.absolute
#print axioms TransportAudit.Risk.squared

-- RiskClosure
#print axioms TransportAudit.Risk.from_approximation
#print axioms TransportAudit.Risk.finite_sample

-- IntegerRules
#print axioms TransportAudit.Examples.momentsFive
#print axioms TransportAudit.Examples.regularFive
#print axioms TransportAudit.Examples.momentsTen
#print axioms TransportAudit.Examples.regularTen
