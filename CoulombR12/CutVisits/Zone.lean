import CoulombR12.CutVisits.Bound

/-! Borel hull for the two possible orders of the forced and unforced endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutVisits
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
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}

open Returns (Weights Threshold Buffered)
open Returns.Chart (visitsTwo Twin multiplier multiplier_pos)
open OrdinaryCost (nearby)
open CutControl (gap₀ Aligned ends Large)
open DoubleVisit (Twice)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {U : Force σ} {D Q τ p : ℝ} {o : Bool}

def area (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (τ p Q : ℝ) (U : Force σ) : Set Twin :=
  reach F S n τ p Q U ∪ Prod.swap ⁻¹' reach F S n τ p Q U

def target (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (τ p Q : ℝ) (U : Force σ) :=
  toMeasurable volume (area F S n τ p Q U)

lemma measurable (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (τ p Q : ℝ) (U : Force σ) : MeasurableSet (target F S n τ p Q U) :=
  measurableSet_toMeasurable ..

lemma price (b : Bound F S n D τ) (cost : U.cost ≤ Q) (qp : 0 < Q) (qu : Q ≤ D)
    (pl : (n:ℝ)^(-(1:ℝ)) ≤ p) (pu : p ≤ Q) :
    volume (target F S n τ p Q U) ≤ 2 * rate n τ p Q U := by
  have t := b.volume_le U p Q cost qp qu pl pu
  unfold target area
  rw [measure_toMeasurable,two_mul]
  exact (measure_union_le ..).trans
    (add_le_add t ((Measure.measurePreserving_swap.measure_preimage_le _).trans t))

lemma reverse (x : Twice P i₀ l₀ s q) : Twice P l₀ i₀ s q := by
  obtain ⟨u,h,y,k,d,v,f⟩ := x
  exact ⟨u,h,y,k,d,by rwa [P.r_symm],by rwa [P.r_symm]⟩

def Model (d₀ : Line a₀ N) (V : Fin n → Force σ) (U : Force σ) :=
  (V (vertex d₀ 0) = U ∧ V (vertex d₀ d₀.len) = 0) ∨
  (V (vertex d₀ 0) = 0 ∧ V (vertex d₀ d₀.len) = U)

end
end CoulombR12.CutVisits
