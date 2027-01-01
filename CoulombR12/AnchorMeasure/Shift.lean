import CoulombR12.AnchorMeasure.Single
import CoulombR12.AnchorMeasure.Project

/-! Averaging the absolute initialization for an unpaired main pin with a uniform charge at fixed relative measurement. -/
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
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {s : Set X} {g₀ : X → Inner (internal a₀)}
    {o₁ o₂ : X → PhasePoint}
    (ms : MeasurableSet s) (mf : Measurable g₀) (mo : Measurable o₁) (mt : Measurable o₂)

def Row (s : Set X) (g₀ : X → Inner (internal a₀)) (j : Ed a₀.q)
    (o₁ : X → PhasePoint) (v : ℝ) (p : PhasePoint) (q : RoughPin) (g : Ed a₀.q → RoughPin) :=
  ∃ ξ ∈ s, ∃ z, g₀ ξ = read (internal a₀) (update g j q,z) ∧ p ∈ closedBall (o₁ ξ) (boxScaleP0 n v)

def domain (s : Set X) (g₀ : X → Inner (internal a₀)) (j : Ed a₀.q)
    (o₁ : X → PhasePoint) (v : ℝ) :=
  {u : PhasePoint × RoughPin | ∃ g, Row s g₀ j o₁ v u.1 u.2 g}

include r₀ pr mem ms mf mo in
theorem project_single
    (live : ∀ ξ ∈ s, ∀ g z, g₀ ξ = read (internal a₀) (g,z) →
      ∀ p ∈ closedBall (o₁ ξ) (boxScaleP0 n v),
        Interior.Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p g z)
    (adm : ∀ p q, allows (laws w cal A v L a₀.F) (internal a₀ \ {j}) 0 Y
      (Row s g₀ j o₁ v p q)) :
    ∃ t, MeasurableSet t ∧ g₀ '' s ⊆ t ∧
      innerLaw (laws w cal A v L a₀.F) (internal a₀) t ≤
        power n (Interior.overhead A v) * Y *
          (volume.prod (laws w cal A v L a₀.F j)) (domain s g₀ j o₁ v) := by
  have : StandardBorelSpace (Inner (internal a₀)) := Interior.standardInner
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let K : Set (X × PhasePoint) := {u | dist u.2 (o₁ u.1) ≤ boxScaleP0 n v}
  have mk : MeasurableSet K := measurableSet_le
    (measurable_snd.dist (mo.comp measurable_fst)) measurable_const
  have np := zero_lt_one.trans_le r₀.limit.n₁
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw (laws w cal A v L a₀.F) (internal a₀)) volume ms mf mk
      (b := size (boxScaleP0 n v)) (fun ξ _ => (size_center (o₁ ξ) _).symm.le)
  have sub (p q g) (h : line a₀ j (Prod.mk p ⁻¹' U) q g) : Row s g₀ j o₁ v p q g := by
    obtain ⟨z,h⟩ := h
    obtain ⟨ξ,hξ,e,u⟩ := real p _ h
    exact ⟨ξ,hξ,z,e,u⟩
  have a := single_total (β:=β) (o:=o) (L:=L) (Y:=Y) r₀ pr mem mU
    (fun p g z h => by
      obtain ⟨ξ,hξ,e,u⟩ := real p _ h
      exact live ξ hξ g z e p u)
    (fun p q E m t => adm p q E m (fun g he => sub p q _ (t g he)))
  have b : singles a₀ j U ⊆ domain s g₀ j o₁ v := by
    rintro u ⟨g,h⟩
    exact ⟨g,sub _ _ _ h⟩
  refine ⟨t,ht.meas,ht.sub,?_⟩
  apply (ENNReal.mul_le_mul_iff_right
    (measure_closedBall_pos volume (0:PhasePoint) (boxScaleP0_pos (d:=v) np)).ne'
    measure_closedBall_lt_top.ne).mp
  apply lower.trans
  refine (a.trans (mul_le_mul_right (measure_mono b) _)).trans_eq ?_
  rw [old,Interior.normalize np]
  unfold Interior.size
  ring

end
end CoulombR12.AnchorMeasure
