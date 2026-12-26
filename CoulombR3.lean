import CoulombR3.Section1.Defs
import CoulombR3.Section1.Calculus
import CoulombR3.Section1.Virial
import CoulombR3.Section1.Occupation
import CoulombR3.Section1.Weights
import CoulombR3.Section1.Secant
import CoulombR3.Section1.FirstMoment
import CoulombR3.Section1.GroupOps
import CoulombR3.Section1.Characteristic
import CoulombR3.Section1.SystemWeights
import CoulombR3.Section1.Prob.Bernstein
import CoulombR3.Section1.TestGroupRestrict
import CoulombR3.Section1.TimeGrid
import CoulombR3.Section1.ProbeAcceleration
import CoulombR3.Section1.ProbeGeometry
import CoulombR3.Section1.RadialIntegral
import CoulombR3.Section1.ProbeFubini
import CoulombR3.Section1.ProbeSystem
import CoulombR3.Section1.ProbeSingle
import CoulombR3.Section1.ProbeMeasurable
import CoulombR3.Section1.ProbeGrid
import CoulombR3.Section1.Probe
import CoulombR3.Section1.ProbeConcentration
import CoulombR3.Section1.Net
import CoulombR3.Section1.GroupRelabel
import CoulombR3.Section1.NetAllClasses
import CoulombR3.Section1.NetCorollary
import CoulombR3.Section1.ProbeProof
import CoulombR3.Section1.Bulk
import CoulombR3.Section1.BulkCombinatorics
import CoulombR3.Section1.BulkInitialSeparation
import CoulombR3.Section1.BulkProof
import CoulombR3.Section2.Kernels
import CoulombR3.Section2.Paths
import CoulombR3.Section2.Fan
import CoulombR3.Section2.FanPresent
import CoulombR3.Section2.FanBXZ
import CoulombR3.Section2.FanEndpoints
import CoulombR3.Section2.FanProof
import CoulombR3.Section2.FanProposition
import CoulombR3.Section2.FanPhysical
import CoulombR3.Section2.FanPathTests
import CoulombR3.Section2.FanTheorem
import CoulombR3.Section2.Pulse
import CoulombR3.Section2.Remainder
import CoulombR3.Section2.Packing
import CoulombR3.Section2.PackTree
import CoulombR3.Section2.PackLemma
import CoulombR3.Section2.Local
import CoulombR3.Section2.Rough
import CoulombR3.Section2.Encounter
import CoulombR3.Section2.Variational
import CoulombR3.Section2.WeightedGraph
import CoulombR3.Section2.Deletion
import CoulombR3.Section2.Counting
import CoulombR3.Section2.Induced
import CoulombR3.Section2.TreeBranches
import CoulombR3.Section2.Rank
import CoulombR3.Section2.Selection
import CoulombR3.Section2.Terminal
import CoulombR3.Section2.Dominant
import CoulombR3.Section2.Sync
import CoulombR3.Section2.Reduce
import CoulombR3.Section2.PulseWidth
import CoulombR3.Section2.PulseGeometry
import CoulombR3.Section2.PulseDensity
import CoulombR3.Section2.HardPredictScales
import CoulombR3.Section2.LocalMain
import CoulombR3.Section2.LocalPhysical
import CoulombR3.Section2.LocalTests
import CoulombR3.Section2.RoughMain
import CoulombR3.Section2.RoughVelocity
import CoulombR3.Section2.RoughPinVolume
import CoulombR3.Section2.LocalAngular
import CoulombR3.Section2.LocalBulk
import CoulombR3.Section2.LocalProfiles
import CoulombR3.Section2.RoughRotation
import CoulombR3.Section2.RoughCutDensity
import CoulombR3.Section2.RoughTreeVolume
import CoulombR3.Section2.RoughHardStability
import CoulombR3.Section2.LocalOccurrence
import CoulombR3.Section2.LocalTheorem
import CoulombR3.Section2.RoughOutVelocity
import CoulombR3.Section2.RoughIntegrationOrder
import CoulombR3.Section2.RoughSpectralCrossing
import CoulombR3.Section2.RoughRiccati
import CoulombR3.Section2.RoughCutUniform
import CoulombR3.Section2.RoughCutFubini
import CoulombR3.Section2.RoughDetachedGraph
import CoulombR3.Section2.RoughDetachedPath
import CoulombR3.Section2.RoughCutParameters
import CoulombR3.Section2.RoughTreeReconstruction
import CoulombR3.Section2.RoughPackedCuts
import CoulombR3.Section2.RoughPinProduct
import CoulombR3.Section2.RoughCutRetention
import CoulombR3.Section2.RoughBranchMerge
import CoulombR3.Section2.RoughCutSequence
import CoulombR3.Section2.RoughCutStage
import CoulombR3.Section2.RoughActualGoodBound
import CoulombR3.Section2.RoughPackedLayout
import CoulombR3.Section2.RoughCutRoots
import CoulombR3.Section2.RoughBadCutFrame
import CoulombR3.Section2.RoughActualBad
import CoulombR3.Section2.RoughActualBranches
import CoulombR3.Section2.RoughActualHit
import CoulombR3.Section2.RoughSubLayout
import CoulombR3.Section2.RoughBadGroups
import CoulombR3.Section2.RoughGoodGroups
import CoulombR3.Section2.RoughPackedGroups
import CoulombR3.Section2.RoughActualCutSupport
import CoulombR3.Section2.RoughLongScales
import CoulombR3.Section2.RoughPinSections
import CoulombR3.Section2.RoughShortSelection
import CoulombR3.Section2.RoughFixedCut
import CoulombR3.Section2.RoughShortDependency
import CoulombR3.Section2.RoughShortFlow
import CoulombR3.Section2.RoughShortReturn
import CoulombR3.Section2.RoughShortHit
import CoulombR3.Section2.RoughShortTerminal
import CoulombR3.Section2.RoughShortProduct
import CoulombR3.Section2.RoughShortSuccessor
import CoulombR3.Section2.RoughShortHardFlow
import CoulombR3.Section2.RoughShortOrbit
import CoulombR3.Section2.RoughExteriorFour
import CoulombR3.Section2.RoughChordBranches
import CoulombR3.Section2.RoughShortHardActual
import CoulombR3.Section2.RoughShortActualCover
import CoulombR3.Section2.RoughFixedChord
import CoulombR3.Section2.RoughShortExclusion
import CoulombR3.Section2.RoughRecondition
import CoulombR3.Section2.RoughPackedRecondition
import CoulombR3.Section2.RoughFromPack
import CoulombR3.Section2.RoughIncidentIntegral
import CoulombR3.Section2.RoughFixedEnds
import CoulombR3.Section2.RoughPaidProduct
import CoulombR3.Section2.RoughProposition
import CoulombR3.Section2.RoughSO3
import CoulombR3.Section2.MixedJoined
import CoulombR3.Section2.RoughRaw
import CoulombR3.Section2.BeforeTerminal
import CoulombR3.Section2.RankConsequences
import CoulombR3.Section2.ClassicalBeforeTerminal
import CoulombR3.Section2.MixedSubinterval
import CoulombR3.Section2.CoulombClassical
import CoulombR3.Section2.PicardLifespan
import CoulombR3.Section2.PicardUpgrade
import CoulombR3.Section2.JetExistence
import CoulombR3.Section2.ClassicalInitial
import CoulombR3.Section3.Words
import CoulombR3.Section3.External
import CoulombR3.Section3.Diagonal
import CoulombR3.Section3.Pins
import CoulombR3.Section3.PinMoments
import CoulombR3.Section3.Jacobian
import CoulombR3.Section3.Restore
import CoulombR3.Section3.Vol
import CoulombR3.Section3.TreeCompare
import CoulombR3.Section3.Count
import CoulombR3.Section3.Plain
import CoulombR3.Section3.Specified
import CoulombR3.Section3.Velocity
import CoulombR3.Section3.LagSpread
import CoulombR3.Section3.PairAnchor
import CoulombR3.Section3.LocalInterval
import CoulombR3.Section3.TwoCycles
import CoulombR3.Section2.TowerLimit
import CoulombR3.Section2.TowerClassical
import CoulombR3.Section1.NetClosed
import CoulombR3.Section1.ProbeIntervals
import CoulombR3.Section1.WeightTotal
import CoulombR3.Section2.SeparationAC
import CoulombR3.Section2.PrimitiveInput
import CoulombR3.Section2.RoughEdges
import CoulombR3.Section2.RankPaper
import CoulombR3.Section2.LocalList
import CoulombR3.Section1.ProbeLocal
import CoulombR3.Section2.FreePin
import CoulombR3.Section2.PinDensity
import CoulombR3.Section1.FirstMomentAC
import CoulombR3.Section2.PinRough
import CoulombR3.Section2.Outreach
import CoulombR3.Section2.Allocation
import CoulombR3.Section2.ChainHit
import CoulombR3.Section2.PinBounds
import CoulombR3.Section2.PrefixMass
import CoulombR3.Section2.FiniteParticles
import CoulombR3.Section2.DStarDensity
import CoulombR3.Section2.StampPath
import CoulombR3.Section2.TerminalPaper
import CoulombR3.Section2.DominantTrees
import CoulombR3.Section2.DominantArms
import CoulombR3.Section2.DominantTimes
import CoulombR3.Section2.DominantCost
import CoulombR3.Section2.DominantHalf
import CoulombR3.Section2.DominantCap
import CoulombR3.Section2.DominantLaw
import CoulombR3.Section2.DominantBoundary
import CoulombR3.Section2.SyncCover
import CoulombR3.Section2.SyncGaps
import CoulombR3.Section2.SyncQuant
import CoulombR3.Section2.SyncPhysical
import CoulombR3.Section2.SyncTests
import CoulombR3.Section2.SyncJoin
import CoulombR3.Section2.SyncLags
import CoulombR3.Section2.SyncEndpoint
import CoulombR3.Section2.SyncComponents
import CoulombR3.Section2.ReduceCost
import CoulombR3.Section2.ReduceChain
import CoulombR3.Section2.ReduceStop
import CoulombR3.Section2.ReduceMove
import CoulombR3.Section2.ReduceChord
import CoulombR3.Section2.ReduceLocal
import CoulombR3.Section2.ReduceExterior
import CoulombR3.Section2.ReduceSeed
import CoulombR3.Section2.ReduceBlocks
import CoulombR3.Section2.ReduceTree
import CoulombR3.Section2.ReduceBudget
import CoulombR3.Section2.ReduceAll
import CoulombR3.Section2.ReduceQuotient
import CoulombR3.Section2.ReducePruning
import CoulombR3.Section2.ReducePrescribed
import CoulombR3.Section2.ReducePair
import CoulombR3.Section2.ReduceRun
import CoulombR3.Section2.ReduceLift
import CoulombR3.Section2.ReduceFinish
import CoulombR3.Section2.ReduceRoots
import CoulombR3.Section2.ReduceCharge
import CoulombR3.Section2.ReduceSparse
import CoulombR3.Section2.ReduceSelected
import CoulombR3.Section2.ReduceOrder
import CoulombR3.Section2.ReduceGlue
import CoulombR3.Section2.ReduceTwoStage
import CoulombR3.Section2.ReduceInternal
import CoulombR3.Section2.ReducePaths
import CoulombR3.Section2.ReducePhysical
import CoulombR3.Section2.ReduceActualChord
import CoulombR3.Section2.ReduceSchedule
import CoulombR3.Section2.ReduceExpand
import CoulombR3.Section2.ReduceMulti
import CoulombR3.Section2.ReduceCut
import CoulombR3.Section2.ReduceTrace
import CoulombR3.Section2.ReduceSeedTrace
import CoulombR3.Section2.ReduceActive
import CoulombR3.Section2.ReduceBound
import CoulombR3.Section2.ReduceIndexed
import CoulombR3.Section2.ReduceRootLift
import CoulombR3.Section2.ReduceRootStop
import CoulombR3.Section2.ReduceSwap
import CoulombR3.Section2.ReduceSplice
import CoulombR3.Section2.ReduceUnique
import CoulombR3.Section2.ReduceJournal
import CoulombR3.Section2.ReduceReorient
import CoulombR3.Section2.ReduceDetached
import CoulombR3.Section2.ReduceTrueChord
import CoulombR3.Section2.ReduceOuter
import CoulombR3.Section2.ReduceSeedIndexed
import CoulombR3.Section2.ReduceAnchor
import CoulombR3.Section2.ReducePull
import CoulombR3.Section2.ReduceInside
import CoulombR3.Section2.ReduceEndpoint
import CoulombR3.Section2.ReduceConclusion
import CoulombR3.Section2.ReduceInsideRoots
import CoulombR3.Section2.ReduceRooted
import CoulombR3.Section2.ReduceReplay
import CoulombR3.Section2.ReduceBind
import CoulombR3.Section2.ReduceFixed
import CoulombR3.Section2.ReduceBoundSeed
import CoulombR3.Section2.ReduceTransfer
import CoulombR3.Section2.ReducePaper
import CoulombR3.Section3.WordsFinal
import CoulombR3.Section3.ExternalBounds
import CoulombR3.Section3.ExternalRatio
import CoulombR3.Section3.ExternalBackward
import CoulombR3.Section3.ExternalSolution
import CoulombR3.Section3.DiagonalStays
import CoulombR3.Section3.DiagonalFlow
import CoulombR3.Section3.DiagonalIntegral
import CoulombR3.Section3.DiagonalExtension
import CoulombR3.Section3.DiagonalPhysical
import CoulombR3.Section3.DiagonalBackward
import CoulombR3.Section3.DiagonalStopped

import CoulombR3.Section3.DiagonalPrefix

import CoulombR3.Section3.DiagonalTheorem

import CoulombR3.Section3.PinsPoint

import CoulombR3.Section3.PinsPayment

import CoulombR3.Section3.PinsCosts

import CoulombR3.Section3.PinsInstalled

import CoulombR3.Section3.MomentPath

import CoulombR3.Section3.MomentTheorem

import CoulombR3.Section3.OrbitRhs

import CoulombR3.Section3.OrbitVolume

import CoulombR3.Section3.CoordinatesKick

import CoulombR3.Section3.CoordinatesInsert

import CoulombR3.Section3.CoordinatesCharge

import CoulombR3.Section3.CoordinatesDet

import CoulombR3.Section3.CoordinatesZero

import CoulombR3.Section3.CoordinatesMatching

import CoulombR3.Section3.CoordinatesFinal

import CoulombR3.Section3.CoordinatesInstalled

import CoulombR3.Section3.CoordinatesPrepared

import CoulombR3.Section3.CoordinatesInjective

import CoulombR3.Section3.CoordinatesPlain

import CoulombR3.Section3.CoordinatesTheorem

import CoulombR3.Section3.RestoreSlow

import CoulombR3.Section3.RestoreEdges

import CoulombR3.Section3.RestoreTheorem

import CoulombR3.Section3.VolumeOriented

import CoulombR3.Section3.VolumeInvest

import CoulombR3.Section3.VolumeEdges

import CoulombR3.Section3.VolumeTheorem

import CoulombR3.Section3.VolumeRotation

import CoulombR3.Section3.VolumeBridgeLaw

import CoulombR3.Section3.VolumeSlowLaw

import CoulombR3.Section3.VolumeAlternative

import CoulombR3.Section3.VolumeExtra

import CoulombR3.Section3.KickValid

import CoulombR3.Section3.KickPhysical

import CoulombR3.Section3.CoarseIndex

import CoulombR3.Section3.CoarseGlobal

import CoulombR3.Section3.CoarseUnique

import CoulombR3.Section3.CoarseMeas

import CoulombR3.Section3.CoarsePanel

import CoulombR3.Section3.CoarseMany

import CoulombR3.Section3.CoarseTheorem

import CoulombR3.Section3.CountProbability

import CoulombR3.Section3.CountTheorem

import CoulombR3.Section3.CountPin

import CoulombR3.Section3.StartBoostLaw

import CoulombR3.Section3.StartDecay

import CoulombR3.Section3.StartRankSum

import CoulombR3.Section3.StartTheorem

import CoulombR3.Section3.PlainSpecified

import CoulombR3.Section3.PlainRestrict

import CoulombR3.Section3.PlainBoxes

import CoulombR3.Section3.PlainPay

import CoulombR3.Section3.PlainEncode

import CoulombR3.Section3.PlainSummation

import CoulombR3.Section3.PlainExponents

import CoulombR3.Section3.PlainMarkov

import CoulombR3.Section3.PlainDecay

import CoulombR3.Section3.StopPair

import CoulombR3.Section3.StopBefore

import CoulombR3.Section3.StopFirst

import CoulombR3.Section3.StopPositive

import CoulombR3.Section3.StopTheorem

import CoulombR3.Section3.SeedRestore

import CoulombR3.Section3.SeedProduct

import CoulombR3.Section3.SeedTime

import CoulombR3.Section3.SeedSummation

import CoulombR3.Section3.SeedOriginal

import CoulombR3.Section3.SeedTariffPay

import CoulombR3.Section3.SeedTheorem

import CoulombR3.Section3.SeedSuite

import CoulombR3.Section3.SpeedCharge

import CoulombR3.Section3.SpeedOrbit

import CoulombR3.Section3.SpeedEnroll

import CoulombR3.Section3.SpeedTheorem

import CoulombR3.Section3.SpeedReturnTest

import CoulombR3.Section3.SpeedRepeatTheorem

import CoulombR3.Section3.LagPropagate

import CoulombR3.Section3.LagTheorem

import CoulombR3.Section3.SpreadGap

import CoulombR3.Section3.SpreadAtom

import CoulombR3.Section3.SpreadDelivery

import CoulombR3.Section3.SpreadApply

import CoulombR3.Section3.SpreadSurround

import CoulombR3.Section3.SpreadTransaction

import CoulombR3.Section3.SpreadMonotone

import CoulombR3.Section3.SpreadTheorem

import CoulombR3.Section3.AnchorMotion

import CoulombR3.Section3.AnchorFollowing

import CoulombR3.Section3.AnchorUniform

import CoulombR3.Section3.AnchorAccurate

import CoulombR3.Section3.AnchorFastBill

import CoulombR3.Section3.AnchorMajor

import CoulombR3.Section3.AnchorOffer

import CoulombR3.Section3.ChordRemove

import CoulombR3.Section3.ChordCover

import CoulombR3.Section3.ChordOne

import CoulombR3.Section3.NearSurge

import CoulombR3.Section3.NearTheorem

import CoulombR3.Section3.WindowForest

import CoulombR3.Section3.WindowFar

import CoulombR3.Section3.WindowUnweight

import CoulombR3.Section3.WindowCatalogue

import CoulombR3.Section3.WindowTheorem

import CoulombR3.Section3.DoubleSquare

import CoulombR3.Section3.DoubleImproved

import CoulombR3.Section3.CoreRankOrder

import CoulombR3.Section3.LedgerHigh

import CoulombR3.Section3.RetainLow

import CoulombR3.Section3.ResidenceField

import CoulombR3.Section3.ResidenceWalk

import CoulombR3.Section3.ConfirmBounds

import CoulombR3.Section3.ConfirmLower

import CoulombR3.Section3.ConfirmUpper

import CoulombR3.Section3.JoinedReceipt

import CoulombR3.Section3.JoinedTwoint

import CoulombR3.Section3.JoinedLowRare

import CoulombR3.Section3.JoinedCycles

import CoulombR3.Section4.RatesTheorem

import CoulombR3.Section4.EnergyUStatistic

import CoulombR3.Section4.EnergyRate

import CoulombR3.Section4.EnergyLimits

import CoulombR3.Section4.MarginalRegularize

import CoulombR3.Section4.MarginalRate

import CoulombR3.Section4.MarginalTheorem

import CoulombR3.Section4.MeanFieldLocal

import CoulombR3.Section4.InitialWindowFormula

import CoulombR3.Section4.InitialWindowBoundary

import CoulombR3.Section4.InitialWindowEstimates

import CoulombR3.Section4.InitialWindowTheorem

import CoulombR3.Section4.UnitsClassical

import CoulombR3.Section4.UnitsMarginal

import CoulombR3.Section4.UnitsMoments

import CoulombR3.Section4.UnitsArbitrary

import CoulombR3.Section4.DilutionTheorem

import CoulombR3.Section4.WarmTheorem

import CoulombR3.Section4.SingularityTagged

import CoulombR3.Section4.MainTheorem
