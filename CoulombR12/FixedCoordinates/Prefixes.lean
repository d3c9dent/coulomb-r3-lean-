import CoulombR12.ExteriorResponse.Diagonal
import CoulombR12.PinEstimates.Stage
import CoulombR12.Response.Coordinates

/-! Physical comparison data independent of the probabilistic stopping construction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedCoordinates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {q : Order H} {p : Scales.Tiny w ε}
open Response
open ExteriorResponse (SelectedPrefix Untriggered Compared)
open Centres (l rgt)
set_option maxRecDepth 4096

/-- One selected physical prefix. β denotes the bulk remainder constant.
The test at the chosen slot is only required in addition to the first
local tests already contained in SelectedPrefix. -/
structure Prefix (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β ε D Z : ℝ) (r : ℕ) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  input : SelectedPrefix cal w A H Λ β ε D Z hn hc
  single : Pruning.IsSingle B A P
  test : NoStrictPhysicalLocalTests P (Scales.params w r) B.T A.Tbar A.A

structure Prepared (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z : ℝ) (r : ℕ) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop extends
    Prefix w cal A Λ β ε D Z r H hn hc where
  data : Dates.Ready cal A w.p Λ d M P

variable (x : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (x' : Prepared w cal A Λ β d M ε D Z r H hn hc')
    (f : Record w B A M K d Z k b r hn hc q t ρ U Y o)
    (g : Record w B A M K d Z k b r hn hc' q t ρ U Y o)

include x in
theorem Prepared.physical : Orbit.Physical P := by
  obtain ⟨_,_,_,_,_,a⟩ := x.input.prior.data
  obtain ⟨_,_,z,_,s,_,v,m,n,_,u,_⟩ := a.physical
  exact ⟨z,s,v,m,n,u⟩

include x in
theorem Prepared.chosen :
    Extraction.selected w B A ε D Z P.t₁ hn (labels hn hc) H := x.input.chosen

include x x' in
theorem Prepared.twin : Twin P Q := ⟨hn,x.physical,x'.physical⟩

include x x' f g in
theorem compared (out : ∀ i ∉ H.verts, history P 0 i = history Q 0 i) :
    Compared (x.twin x') cal w A H Λ β ε D Z :=
  ⟨x.input,x'.input,fun j m => (f.dist j m).trans (g.dist j m).symm,out⟩

end
end CoulombR12.FixedCoordinates
