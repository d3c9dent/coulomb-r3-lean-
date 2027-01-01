import CoulombR12.AnchorMeasure.Center

/-! Recover the diameter of the old relative variable at fixed remaining dates after conditioning at zero. -/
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

include r₀ a₁ a₂ lim pair mem pr l r l' r' in
lemma measured (mv : Interior.Moved a₀ v₁ v₂) :
    dist (y₁.1 j) (y₂.1 j) ≤ 2 * SingleAnchor.span F w Z k b n χ := by
  let x := a₀.turn.father j
  let y := a₀.turn.child j
  have e : a₀.q.order.R.Adj y x := by
    have h : j.val ∈ a₀.q.order.R.edgeSet := pair
    rw [a₀.turn.names] at h
    exact h
  have t := Measured.Data.anchor_in a₁ j
  have t' := Measured.Data.anchor_in a₂ j
  have same : Measured.anchor a₀.turn a₀.i v₁ 0 a₀.F a₀.S j =
      Measured.anchor a₀.turn a₀.i v₂ 0 a₀.F a₀.S j :=
    Interior.block a₁.real a₂.real pr mv (Interior.ends a₀.turn mem).1
      (Interior.ends a₀.turn mem).2 e
  rw [←same] at t'
  have h := SingleAnchor.block r₀ a₁.real a₂.real lim e.symm l l' r r'
  let u := Measured.anchor a₀.turn a₀.i v₁ 0 a₀.F a₀.S j
  have ht : u ∈ common P Q := ⟨t.1,le_min t.2 t'.2⟩
  have p (i : H.verts) (m : i ∈ ({x,y} : Set H.verts)) :
      dist (history P u i) (history Q u i) ≤ SingleAnchor.span F w Z k b n χ := by
    rw [dist_eq_norm,Prod.norm_def]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))).trans (h _ m _ ht)
  rw [Data.measured a₁ pair,Data.measured a₂ pair,←same,two_mul]
  exact (dist_sub_sub_le ..).trans (add_le_add (p y (by simp)) (p x (by simp)))

end
end CoulombR12.AnchorMeasure
