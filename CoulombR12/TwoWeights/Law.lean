import CoulombR12.TwoWeights.Weights

/-! Normalization of the actual fresh laws on all omitted coordinates, including nonedges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoWeights
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁)
open FirstEquality (retained Rest)
open TreeVolume (label Times)
open Specification (probability probabilities omittedIntegral)
open Seeds (graphOf invFactor)
open TwoIntegral (History)
open scoped Interval ContDiff
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ H d μ M Q X δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Specification.Route w U}
    {j : Sym2 (Fin n)} {g : LocalEdge h.P}

def ν (h : History F w A n μ) (r : Specification.Route w U) (M : ℝ)
    (e : omitted r) :=
  probability (Pins.along U (Seeds.clocks w F.base A M r h.hn h.hc) e.val)

lemma present : graphOf r ≤ U :=
  (Subgraph.map_mono (show r.J ≤ ⊤ from le_top)).trans_eq (Subgraph.map_hom_top U)

namespace Source
variable (z : Source h r cal d M)
include z

lemma normalized (e : omitted r) : IsProbabilityMeasure (ν h r M e) := by
  let μ₀ := Seeds.clocks w F.base A M r h.hn h.hc
  have l : ∀ j, IsFiniteMeasure (μ₀ j) :=
    Chords.clock_finite z.schedule.setup F.base A w r.i M _
  apply Specification.normalized (μ:=Pins.along U μ₀ e.val)
  by_cases b : e.val ∈ U.edgeSet
  · rw [Pins.along,ite_eq_left b]
    exact Seeds.clocks_pos z.schedule _ _
  simp [Pins.along,b]

lemma full (g : LocalEdge h.P) :
    (g.omega F.base.T A.Tbar A.A).restrict (Iic h.P.t₁) = g.omega F.base.T A.Tbar A.A := by
  let _ := (z.schedule.setup.omega F.base A g).finite
  apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
  rw [Measure.restrict_apply_univ]
  have t := z.schedule.setup.real_end F.base A g
  unfold Graph.realMass Marks.wt Marks.weight at t
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using congrArg ENNReal.ofReal t

lemma exact_law (e : omitted r) (m : e.val ∈ (graphOf r).edgeSet) :
    ν h r M e = TwoSheet.laws h (edge h r) e := by
  have a : e.val ∈ U.edgeSet := Subgraph.edgeSet_mono present m
  have q : Seeds.clocks w F.base A M r h.hn h.hc e.val =
      (edge h r e).omega F.base.T A.Tbar A.A := by
    unfold Seeds.clocks Chords.clock
    rw [comp_apply,Dates.fresh,ite_eq_right (z.off _ m),Graph.law,
      ite_eq_right (z.off _ m),z.unit_ratio m,ENNReal.ofReal_one,one_smul,z.full]
    rfl
  have p := (Real.rpow_pos_of_pos (TwoSheet.count_pos h) _).trans_le (z.floor m)
  let _ := (z.schedule.setup.omega F.base A (edge h r e)).finite
  rw [ν,Pins.along,ite_eq_left a,q,probability,TwoSheet.laws,
    ENNReal.ofReal_inv_of_pos (show 0 < PairKernel.mass F.base A (edge h r e) from p),
    PairKernel.mass,Marks.weight,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma chords (b₀ : Fin 2 ↪ omitted r)
    (m : ∀ i, (b₀ i).val ∈ (graphOf r).edgeSet) :
    TwoSheet.OnChords h (edge h r) b₀ (ν h r M) :=
  fun i => z.exact_law _ (m i)

end Source

end
end CoulombR12.TwoWeights
