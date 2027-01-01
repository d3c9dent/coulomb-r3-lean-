import CoulombR12

/-! Inspect the exact public types, concrete return and conclusion predicates,
and axiom dependencies. No additional axioms or instances are introduced. -/
open CoulombR12
open CoulombR3.Section4.Main

#check @CoulombR12.paper_statement
#print axioms CoulombR12.paper_statement
#check @CoulombR12.theorem_A
#print axioms CoulombR12.theorem_A
#print Statement.phase
#print Statement.coupledFlow
#print Statement.M
#print Statement.E
#print Statement.W
#print Statement.Ω
#print Statement.balls
#print Statement.integralW
#check @Statement.phase_solves
#check @Statement.phase_unique
#check @Statement.conditions_iff
#print axioms Statement.conditions_iff
#print axioms Statement.singleton

#check @CoulombR12.mean_field_limit
#check @CoulombR12.mean_field_classical
#check @CoulombR12.weighted_of_rates
#check @CoulombR12.Rates.proposition_rates
#print CoulombR12.Rates.NormalizedWeighted
#check @CoulombR12.Rates.normalizedWeighted
#check @CoulombR12.mean_field_explicit_window

#print CoulombR12.C11.Regular
#print CoulombR3.Section2.Background.Picard.Tower.First
#print CoulombR12.Density
#print CoulombR12.Returns.Weights
#print CoulombR12.Returns.massCondition
#print CoulombR12.Returns.elasticCondition
#print CoulombR12.Returns.returnCondition
#print CoulombR12.Returns.weighted
#print CoulombR12.Returns.pairWeight
#print CoulombR12.Returns.tests
#print CoulombR12.Returns.away
#print CoulombR12.Returns.lag
#print CoulombR12.Returns.pre
#print CoulombR12.Returns.pos
#print CoulombR12.Units.Result
#print CoulombR12.Main.Dynamics
#print CoulombR12.Conclusions
#print iid
#print SolvesA
#print RatesOn
#print OnEvent
#print meanSquare
#print CoulombR3.Section1.coulombK
#print CoulombR3.Section1.phaseDensity
#print CoulombR3.Section1.bulkSupOn
#print CoulombR3.Section4.Averages.copies
#print acceleration
#print atoms
#print euclideanCosts
#print W₂
#print kinN
#print potN
#print kinLimit
#print potLimit
#print marginalLaw
#print CoulombR3.Section4.Marginal.tv
#print CoulombR3.Section4.Marginal.gaps
#print reference
#print coupled
#print uniformError
#print pathDistance
#print CoulombR3.Section4.Quadratic.sq
#print energyErrors
#print variation
#print peakLoss
#print MomentLimit
#print PathLimit

#print axioms CoulombR12.Rates.proposition_rates
#print axioms CoulombR12.Rates.normalizedWeighted
#print axioms CoulombR12.weighted_of_rates
#print axioms CoulombR12.mean_field_limit
#print axioms CoulombR12.mean_field_classical
#print axioms CoulombR12.mean_field_explicit_window

#check @CoulombR12.mean_field_shooting
#print CoulombR12.RankTest.S
#print CoulombR12.ElasticRank.ConditionT
#print CoulombR12.ElasticRank.linear
#print CoulombR12.Returns.Admissible
#print CoulombR12.Returns.selected
#print axioms CoulombR12.Rates.proposition_admissible
#print axioms CoulombR12.mean_field_shooting
#print axioms CoulombR12.Secants.unit_global
#print axioms CoulombR12.ElasticRank.admissible


#check @CoulombR12.mean_field_directional
#check @CoulombR12.strict_directional
#check @CoulombR12.negative_example
#print CoulombR12.Directional.constant
#print CoulombR12.Directional.quotients
#print CoulombR12.Directional.Trial
#print CoulombR12.Directional.Square
#print CoulombR12.Directional.m
#print CoulombR12.IntervalChange.values
#print CoulombR12.IntervalChange.sigma₂
#print CoulombR12.Markers.Asymmetric
#print CoulombR12.Markers.Trivial
#print CoulombR12.Returns.unitWeights
#print axioms CoulombR12.strict_directional
#print axioms CoulombR12.mean_field_directional
#print axioms CoulombR12.negative_example
#print axioms CoulombR12.RadialExample.reference
#print axioms CoulombR12.Dependence.stable

#check @OriginalLabels.chapter
#print Statement.WeightsExist
#print OriginalLabels.total
#print OriginalLabels.inverse
#print OriginalLabels.impulse
#print OriginalLabels.labelError
#print OriginalLabels.primitive
#print Consequences.Joint
#print axioms OriginalLabels.chapter
#check @StampJoin.lemma_join
#print axioms StampJoin.lemma_join
#check @RemarkDetails.finite_product
#print axioms RemarkDetails.finite_product

-- Direct checks of the range of the auxiliary claims and the supplementary examples.
#check @CoulombR12.ForceWindow.proposition_bulk_windows
#print axioms CoulombR12.ForceWindow.proposition_bulk_windows
#print CoulombR12.Returns.Hypotheses
#print CoulombR12.DirichletDetails.c
#print CoulombR12.DirichletDetails.ratios
#print CoulombR12.AmbientDetails.S
#print CoulombR12.AmbientDetails.J
#print CoulombR12.AmbientDetails.elastic
#print CoulombR12.GeometricCriteria.Strict
#print CoulombR12.GeometricCriteria.EndpointBounds
#print CoulombR12.SupportDetails.Bounds
#check @CoulombR12.GeometricCriteria.remark_D
#check @CoulombR12.GeometricCriteria.remark_S
#print axioms CoulombR12.GeometricCriteria.remark_D
#print axioms CoulombR12.GeometricCriteria.remark_S
#check @CoulombR12.Consequences.corollaries
#check @CoulombR12.Consequences.empirical
#check @CoulombR12.Consequences.growing
#check @CoulombR12.PathLaw.one_label
#print CoulombR3.Section4.Quadratic.jointW2
#print CoulombR3.Section4.Quadratic.jointSq
#check @CoulombR12.RemarkDetails.exponent
#check @CoulombR12.RemarkDetails.positive_exponent
#print axioms CoulombR12.RemarkDetails.exponent

