import CoulombR12.Unforced.Bundle
import CoulombR12.Unforced.Pin

/-! Membership for every point of the averaging ball with the very same fixed internal pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

open Comparison (Facts strongPin)
open Passages.Angles
variable (h : Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Facts cal w A B) (strong : strongPin B T A r₀)
variable (acc : Accurate full F w A B) (sig : Signal full B a T C A i g)
variable {E : Set PhasePoint} {c : ℝ}
open Measured (times points)
open TreeVolume (Orientation Ed)
open PinMoment (edge)
variable {H₁ : Full n} {a₀ : Specification.Route w H₁} {J : Set PhasePoint}
  {C₀ : ℝ} {o : Bool} {t₀ : H₁.verts → ℝ} {use : Set (Ed a₀.q)}
  {L₁ : Volume.Shell a₀.q} {g₁ : Ed a₀.q → RoughPin} {j₀ : Ed a₀.q} {z₁ : PhasePoint}
  (r₁ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J)
  (r₂ : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J a₀.q a₀.mode o t₀ a₀.F a₀.S
    a₀.turn a₀.origin use L₁ (times g₁) (points g₁ z₁) B hn hc)
  (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
  (ok : MixedPins.room w cal A n)
  (low : ∀ j, -A.Tbar ≤ (g₁ j).1)

include h facts acc r₁ r₂ δ₀ term ok low in
theorem measured (s : Screen F S w c₀ d₁ D₁ m₁ n C c E)
    (q : Rays.Ready F cal w A Λ M C n) (u : Beam F cal w A M C n)
    (eq : ∀ j, i ≠ j → Primitive.high full B T A i j → s(i,j) = label a₀.q j₀)
    (l : (n:ℝ)^(1-h₀) ≤ Graph.values F.base A (labels hn hc) (label a₀.q j₀))
    (m : x.val i ∈ Initial.inner F S n)
    (bad : Flight.Fails F S c₀ d₁ D₁ m₁ x i B.t₁ (coarse n)) :
    ¬Volume.tagged a₀.F a₀.q j₀ ∧
    closedBall (x.val i) (Restoration.R Flight.precision n) ⊆ bundle F E n (g₁ j₀) := by
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have a₁ : strongPin B T A (labels hn hc (label a₀.q j₀)) := by
    rw [strongPin,h.setup.size]
    exact (Real.rpow_lt_rpow_of_exponent_lt nn
      (show (7:ℝ)/10 < 1-h₀ by norm_num [h₀])).trans_le l
  refine ⟨fun y => Rays.unmarked h facts a₁ q.small ((r₂.real.tags hn hc j₀).mp y),?_⟩
  by_cases e : ∀ j, i ≠ j → ¬Primitive.high full B T A i j
  · have b : Signal full B a T C A i 0 := .inl ⟨rfl,e⟩
    exact (cover h acc b s m (idle T s.cp n) bad).trans subset_union_left
  push Not at e
  obtain ⟨j,ne,p⟩ := e
  have d := (eq j ne p).symm
  obtain ⟨_,t,r,f⟩ := pin r₁ r₂ δ₀ term ok low d p
  obtain ⟨k,v⟩ := fired h facts (ForceTree.hard h ne p) u q t r
    (labels_spec hn hc s(i,j) (by simpa using ne))
  have b : Signal full B a T C A i (Kick.force n T (Kick.token B i j (g₁ j₀).1)) :=
    .inr ⟨j,_,ne,p,k,rfl,fun j' jn z l => z (ForceTree.partner h δ₀ term jn ne l p)⟩
  have goal₁ := cover h acc b s m v bad
  change closedBall (x.val i) (Restoration.R Flight.precision n) ⊆
    double F (Kick.force_int n T (Kick.token B i j (g₁ j₀).1)) E at goal₁
  rcases f with f|f
  · rw [f] at goal₁
    exact goal₁.trans (subset_union_left.trans subset_union_right)
  rw [f] at goal₁
  exact goal₁.trans (subset_union_right.trans subset_union_right)

end
end CoulombR12.Unforced
