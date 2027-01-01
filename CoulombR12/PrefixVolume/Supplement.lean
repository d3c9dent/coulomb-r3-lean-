import CoulombR12.PrefixVolume.Projection
import CoulombR12.Volume.Flexible

/-! Move a single unsynchronized nonpaired forest time under either small-mass alternative, preserving the anchor choices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Volume
open FixedCoordinates (Prepared Prefix Measurements)
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration B} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
set_option maxRecDepth 4096

include hn hc in
theorem support_date (r : Eligible w cal₀ A Λ β d M ε D Z i H hn hc)
    (f : Response.Record w B A M K₀ d Z k b i hn hc q.order t t₀ F₀ S₀ δ)
    (a : Flexible w cal₀ A Λ d M n) (j : Ed q) (keep : j.val ∈ q.order.forest.edgeSet)
    (np : j.val ∉ q.order.R.edgeSet)
    (weak : Moments.Minor w A (edge H hn hc j.val))
    (ht : s ∈ Dates.domain A (edge H hn hc j.val)) :
    Moments.ExtraDate B A w i (edge H hn hc j.val) s ∧
      Dates.mass B A (edge H hn hc j.val) ≤ P.N^(7/10:ℝ) := by
  have lane := a.lane i f.index r.data r.test
  have op : Moments.OpenEdge B A (Scales.params w i) (edge H hn hc j.val) := by
    rcases f.allowed lane j.val keep np with z|z
    · exact z.outside
    exact fun tag => (z.2.1 tag).elim
  exact Moments.supplementary lane (r.data.size.symm ▸ a.small) op weak ht

theorem Presented.retime (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    (a : Flexible w cal₀ A Λ d M n) (j : Ed q) (keep : j.val ∈ q.order.forest.edgeSet)
    (np : j.val ∉ q.order.R.edgeSet) (no : label q j ∉ q.order.paths)
    (weak : Moments.Minor w A (edge H hn hc j.val))
    (ht : s ∈ Dates.domain A (edge H hn hc j.val)) :
    Presented w cal₀ A Λ β d M ε D Z k (b+1) i q m δ (update v j s) t₀ F₀ S₀ P ∧
    ¬Marks.marked B A.ψ (edge H hn hc j.val) ∧
    ¬Moments.matched B A (Scales.params w i) (edge H hn hc j.val) ∧
    Dates.mass B A (edge H hn hc j.val) ≤ P.N^(7/10:ℝ) := by
  obtain ⟨_,_,t,r,g,rfl,f⟩ := r₁
  obtain ⟨z,y⟩ := support_date r f a j keep np weak ht
  exact ⟨⟨hn,hc,_,r,g,project_one q t j s,change_one f r.data no z⟩,z.2.1,z.2.2.1,y⟩

end
end CoulombR12.PrefixVolume
