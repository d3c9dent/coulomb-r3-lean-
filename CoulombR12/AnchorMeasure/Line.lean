import CoulombR12.AnchorMeasure.Allows

/-! The conditional ordinary-pin estimate when the retained measurement is fixed exactly. -/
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

def line (a₀ : Specification.Route w H) (j : Ed a₀.q) (S : Set (Inner (internal a₀)))
    (q : RoughPin) (g : Ed a₀.q → RoughPin) := (roots (internal a₀) S (update g j q)).Nonempty

lemma set_constant {q₀ : Branch H} (j : Ed q₀) (D₀ : Finset (Ed q₀))
    (ν : Ed q₀ → Measure RoughPin) (f : (Ed q₀ → RoughPin) → ℝ≥0∞) (q : RoughPin) :
    lmarginal ν (D₀ \ {j}) f (update (0:Ed q₀ → RoughPin) j q) =
      lmarginal ν (D₀ \ {j}) (fun g => f (update g j q)) 0 := by
  apply lintegral_congr
  intro g
  apply congrArg f
  funext i
  by_cases a : i = j
  · subst i
    simp [updateFinset_def]
  simp [updateFinset_def,a]

variable (m : MeasurableSet S) (live : ∀ g z, z ∈ roots (internal a₀) S g →
    Interior.Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) z₁ g z)

include r₀ pr mem m live in
lemma fixed (q : RoughPin) (adm : allows (laws w cal A v L a₀.F) (internal a₀ \ {j}) 0 Y
    (line a₀ j S q)) :
    lmarginal (laws w cal A v L a₀.F) (internal a₀ \ {j}) (amount (internal a₀) S)
      (update 0 j q) ≤ old A v n * Y := by
  rw [set_constant]
  apply adm.bound
  · suffices h : Measurable (fun g : Ed a₀.q → RoughPin => update g j q) from (amount_meas m).comp h
    apply Measurable.of_eval
    intro i
    by_cases h : i = j
    · subst i; simp only [update_self]; exact measurable_const
    simp only [update_of_ne h]; exact measurable_pi_apply _
  · intro g
    exact Interior.fibre r₀ pr le_rfl (Interior.ends a₀.turn mem).2 (live _)
  intro g nz
  exact nonempty_of_measure_ne_zero nz

end
end CoulombR12.AnchorMeasure
