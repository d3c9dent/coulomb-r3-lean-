import CoulombR12.Response.Sample

/-! Precise propagation hypotheses consumed by the new measurement map. The two systems can have different witnessing stamps. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

def DiagonalEstimate (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z C : ℝ) (n : ℕ) :=
  ∀ {P Q : GroupSystem n} (T : Twin P Q) (H : Full n),
    Sample F w cal₀ A Λ β d M ε D Z H T.size T.l.one →
    Sample F w cal₀ A Λ β d M ε D Z H T.size T.r.one →
    flags F.base A.ψ (labels T.size T.l.one) = flags F.base A.ψ (labels T.size T.r.one) →
    ∀ r ≤ w.g, Along T F.base A w r H C ε

def OutsideEstimate (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (n : ℕ) :=
  ∀ {P Q : GroupSystem n} (T : Twin P Q) (H : Full n),
    Sample F w cal₀ A Λ β d M ε D Z H T.size T.l.one →
    Sample F w cal₀ A Λ β d M ε D Z H T.size T.r.one →
    flags F.base A.ψ (labels T.size T.l.one) = flags F.base A.ψ (labels T.size T.r.one) →
    (∀ i ∉ H.verts, history P 0 i = history Q 0 i) →
    ∃ R : Exterior.Rules (Fin n), R.H = H ∧ Exterior.Outside R T.kE (duration P Q) n w.α w.σ

end
end CoulombR12.Response
