import CoulombR12.CountEstimates.Prescribed

/-! The two separate products in the specified local majorant of p:seedprob. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CountEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}

variable (setup : Graph.Setup P) (date : 0 ≤ P.t₁) (slot : i ≤ w.g)
open Chords (available)
set_option maxRecDepth 4096

open TreeVolume (Ed Times)
open Volume (Realizes tagged)
open MixedPins (totalPrice)
variable {v₁ : Times q₀} {t₀ : H.verts → ℝ}

/-- Exact pointwise cancellation, before any upper bound on a compact pin
projection. Marked internal edges retain their graph inverse. -/
theorem localmajor (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (D₀ : Finset (Ed q₀)) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Restriction.inverse F.base A q₀ D₀ hn hc * totalPrice F.base A q₀ U D₀ hn hc =
      (∏ j ∈ D₀.filter fun j => ¬tagged U q₀ j,
        ENNReal.ofReal (Marks.weight (edge H hn hc j.val) F.base.T A.Tbar A.A)⁻¹) *
      ∏ j ∈ D₀.filter (tagged U q₀),
        ENNReal.ofReal (Graph.total F.base A (edge H hn hc j.val) P.t₁)⁻¹ := by
  rw [mul_comm,Restriction.cancel r,Restriction.corrected,Finset.prod_filter,
    Finset.prod_filter,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  by_cases t : tagged U q₀ j
  · rw [ite_eq_left t,ite_eq_right (not_not.mpr t),ite_eq_left t,one_mul,
      Graph.total,ite_eq_left ((r.tags hn hc j).mp t)]
  rw [ite_eq_right t,ite_eq_left t,ite_eq_right t,mul_one]

end
end CoulombR12.CountEstimates
