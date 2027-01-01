import CoulombR12.AnchorMeasure.Line

/-! Tonelli bound with the exact time and relative readout of an unpaired main pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorMeasure
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v 2 k b n J₁)
    (a₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (a₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (lim : Limit F w cal A Λ d M ε D Z v χ n)
    (pr : Successive.Proper a₀.q.order)
    (mem : j ∈ internal a₀) (pair : paired a₀.q j)
    (l : z₁ ∈ closedBall (history P 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r : z₂ ∈ closedBall (history P 0 (a₀.turn.child j)) (boxScaleP0 n v))
    (l' : z₁ ∈ closedBall (history Q 0 (a₀.turn.father j)) (boxScaleP0 n v))
    (r' : z₂ ∈ closedBall (history Q 0 (a₀.turn.child j)) (boxScaleP0 n v))

open Returns.Chart (Twin)
open FullMark (inverse exponent)
open Interior (size size_center innerLaw)
variable {p : PhasePoint × PhasePoint} {g g₁ : Ed a₀.q → RoughPin}
    {u : PhasePoint} {E : Set (PhasePoint × PhasePoint)}
    (price : FullMark.Prices F w cal A M 2 v η n J₁)
variable {y : PhasePoint} {G : Ed a₀.q → RoughPin} {q : RoughPin}
    {u₀ : Set RoughPin} {S : Set (Inner (internal a₀))}
    {W Y : ℝ≥0∞}

def singles (a₀ : Specification.Route w H) (j : Ed a₀.q)
    (U : Set (PhasePoint × Inner (internal a₀))) : Set (PhasePoint × RoughPin) :=
  {x | ∃ g, line a₀ j (Prod.mk x.1 ⁻¹' U) x.2 g}

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (mU : MeasurableSet U)
    (one : ∀ p g z, z ∈ roots (internal a₀) (Prod.mk p ⁻¹' U) g →
      Interior.Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p g z)
    (admit : ∀ p q, allows (laws w cal A v L a₀.F) (internal a₀ \ {j}) 0 Y
      (line a₀ j (Prod.mk p ⁻¹' U) q))

include r₀ pr mem mU one admit in
lemma conditional (p : PhasePoint) (R : Set (PhasePoint × RoughPin))
    (sub : singles a₀ j U ⊆ R) (mr : MeasurableSet R) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) (Prod.mk p ⁻¹' U) ≤
      old A v n * Y * laws w cal A v L a₀.F j (Prod.mk p ⁻¹' R) := by
  have m : MeasurableSet (Prod.mk p ⁻¹' U) := measurable_prodMk_left mU
  have h := lmarginal_insert (μ:=laws w cal A v L a₀.F)
    (amount (internal a₀) (Prod.mk p ⁻¹' U)) (amount_meas m)
    (Finset.notMem_erase j (internal a₀))
  rw [Finset.insert_erase mem,←Finset.sdiff_singleton_eq_erase] at h
  rw [integrate m,h,←lintegral_indicator_const (measurable_prodMk_left mr)]
  apply lintegral_mono
  intro q
  by_cases e : q ∈ Prod.mk p ⁻¹' R
  · rw [indicator_of_mem e]
    exact fixed r₀ pr mem m (one p) q (admit p q)
  have empty (g) : roots (internal a₀) (Prod.mk p ⁻¹' U) (update g j q) = ∅ :=
    Set.eq_empty_of_forall_notMem fun z h => e (sub ⟨g,z,h⟩)
  dsimp only
  rw [set_constant]
  simp only [lmarginal,amount,empty,measure_empty,lintegral_zero,zero_le]

include r₀ pr mem mU one admit in
theorem single_total :
    (volume.prod (innerLaw (laws w cal A v L a₀.F) (internal a₀))) U ≤
      old A v n * Y * (volume.prod (laws w cal A v L a₀.F j)) (singles a₀ j U) := by
  rw [←measure_toMeasurable (μ:=volume.prod (laws w cal A v L a₀.F j)) (singles a₀ j U),
    Measure.prod_apply (measurableSet_toMeasurable ..),Measure.prod_apply mU,
    ←lintegral_const_mul _ (measurable_measure_prodMk_left (measurableSet_toMeasurable ..))]
  exact lintegral_mono fun p => conditional r₀ pr mem mU one admit p _
    (subset_toMeasurable ..) (measurableSet_toMeasurable ..)

end
end CoulombR12.AnchorMeasure
