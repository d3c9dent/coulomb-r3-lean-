import CoulombR12.Unforced.Screen

/-! Recover the oriented Kepler force exactly from the unmarked internal measurement. -/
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

include r₁ r₂ δ₀ term ok low in
theorem pin (e : label a₀.q j₀ = s(i,j)) (u : Primitive.high full B T A i j) :
    ¬Volume.tagged a₀.F a₀.q j₀ ∧
    (g₁ j₀).1 ∈ Icc (-A.Tbar) B.t₁ ∧ Rays.central (labels hn hc s(i,j)) M (g₁ j₀).1 ∧
    (Kick.token B i j (g₁ j₀).1 = g₁ j₀ ∨ Kick.token B i j (g₁ j₀).1 = Kick.flip (g₁ j₀)) := by
  let α := a₀.turn
  let y := (α.child j₀).val
  let x := (α.father j₀).val
  have m : s(y,x) = s(i,j) := by rw [label,α.names] at e;exact e
  have l : Primitive.high full B T A y x := by
    rcases Sym2.eq_iff.mp m with q|q
    · rw [q.1,q.2];exact u
    rw [q.1,q.2];exact ForceTree.reverse u
  have b := MixedPins.physical r₂ (α.ne j₀) l
  have k₁ : j₀.val ∈ a₀.q.order.forest.edgeSet := by
    rw [α.names]
    exact MixedPins.forest r₁ r₂ δ₀ term ok
      (show (MixedPins.graph full T A B H₁).Adj (α.child j₀) (α.father j₀) from
        ⟨fun p => α.ne j₀ (congrArg Subtype.val p),l⟩)
  have off : ¬Volume.tagged a₀.F a₀.q j₀ := fun p =>
    MixedPins.mark_low r₂ r₁.regular.reg j₀ p l
  have np := mt (r₂.real.pair_tag _) off
  have t := MixedPins.central r₁ r₂ ok j₀ k₁ np (by rw [α.names];exact b)
  change Rays.central (labels hn hc (label a₀.q j₀)) M (g₁ j₀).1 at t
  rw [e] at t
  refine ⟨off,⟨low _,MixedPins.latest r₂ j₀⟩,t,?_⟩
  have z := r₂.rel.kept j₀ k₁
  rw [datum,ite_eq_right (fun p => np p.1)] at z
  have a : Kick.token B y x (g₁ j₀).1 = g₁ j₀ := Prod.ext rfl z.symm
  rcases Sym2.eq_iff.mp m with q|q
  · left;rw [q.1,q.2] at a;exact a
  right
  rw [q.1,q.2] at a
  exact (Kick.flip_token B j i _).symm.trans (congrArg Kick.flip a)

end
end CoulombR12.Unforced
