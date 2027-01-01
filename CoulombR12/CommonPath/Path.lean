import CoulombR12.CommonPath.Hop
import CoulombR12.CommonPath.Target

/-! Uniform propagation from the root to the tail of the last free edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CommonPath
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
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}

theorem launch {u y z : H.verts} {j : Ed a₀.q}
    (nonempty : U.Nonempty)
    (shared : ∀ i ∈ a₀.J.verts, Shared F w A C U i.val)
    (rel : ∀ i v, i ∈ a₀.J.verts → v ∈ a₀.J.verts → a₀.q.tree.Adj i v →
      s(i,v) ≠ j.val → Relative U i.val v.val)
    (last : VelocityPath.Last a₀ u y z j l) {X : ℝ → PhasePoint}
    (first : Tracks U u.val (factor F w 1) X) :
    ∃ Y, Tracks U z.val (step F w l) Y := by
  obtain ⟨k,h,Y,v⟩ := last.2.2.2
    (fun k m => ∃ Y, Tracks U m.val (step F w k) Y)
    ⟨X,first⟩ (fun i v a b e r k p => by
      obtain ⟨Y,q⟩ := p
      exact hop nonempty (shared v b) (rel i v a b e r) q)
  exact ⟨Y,v.1,fun _ b t m => (v.2 _ b t m).trans
    (mul_le_mul_of_nonneg_right (step_mono F w h) (Primitive.price_nn full))⟩

end
end CoulombR12.CommonPath
