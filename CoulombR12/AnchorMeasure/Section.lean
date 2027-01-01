import CoulombR12.AnchorMeasure.Allows
import CoulombR12.AnchorMeasure.Slice

/-! A uniform bound on ordinary variables survives the integration over the old block measurement. -/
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
variable (m : MeasurableSet S)
    (live : ∀ g z, z ∈ roots (internal a₀) S g →
      Both F w cal A Λ β d M ε D Z v k b J₁ a₀ o L j p g z)

def rows (a₀ : Specification.Route w H) (j : Ed a₀.q) (S : Set (Inner (internal a₀)))
    (g : Ed a₀.q → RoughPin) := ∃ q, (roots (internal a₀) S (update g j q)).Nonempty

include r₀ pair mem lim pr m live in
theorem paired_section
    (adm : allows (laws w cal A v L a₀.F) (internal a₀ \ {j}) 0 Y (rows a₀ j S)) :
    innerLaw (laws w cal A v L a₀.F) (internal a₀) S ≤
      old A v n * (density F.base A n (L.speed j) * second F w Z k b n χ) * Y := by
  rw [integrate m]
  let ν := laws w cal A v L a₀.F
  let f := amount (internal a₀) S
  have h := lmarginal_union ν f (amount_meas m)
    (Finset.sdiff_disjoint (t:=internal a₀) (s:={j}))
  rw [Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr mem)] at h
  rw [h]
  apply adm.bound ((amount_meas m).lmarginal ν (s:={j}))
    (slice r₀ lim pr mem pair live)
  intro g nz
  by_contra no
  have t : ∀ q, roots (internal a₀) S (update g j q) = ∅ := by
    intro q
    exact Set.eq_empty_of_forall_notMem fun z m => no ⟨q,z,m⟩
  exact nz (by simp only [lmarginal_singleton,amount,t,measure_empty,lintegral_zero])

end
end CoulombR12.AnchorMeasure
