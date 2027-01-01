import CoulombR12.FixedCoordinates.Uniform
import CoulombR12.FixedCoordinates.Orientation
import CoulombR12.Ordering.Paths

/-! Physical choices imply every auxiliary reading condition. The synchronized chord supplies its own lower bound for the retained outer quantile. -/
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

/-- The measurements as chosen before any comparison. The graph record
specifies the forest, deletion order, roots and marked blocks. The two sets
are the marks on the graph and the angular matching on the nonpaired forest. -/
structure Measurements (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (M d Z : ℝ) (k b r : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) : Prop where
  order : Ordering.Generated w B A k r hn hc q
  marks : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ U
  angular : ∀ e ∈ q.forest.edgeSet, e ∉ q.R.edgeSet →
    (Moments.matched B A (Scales.params w r) (edge H hn hc e) ↔ e ∈ Y)
  times : ∃ J : Pins.Request n, J.sync = q.paths ∧ PinEstimates.Draw cal A w r k b d M Z H hn hc J t
  roots : ∀ j, q.z j = j → ρ j ∈ Icc 0 P.t₁
  kind : Insertion.Chosen B A w H q.π hn hc o

theorem Measurements.record
    (m : Measurements w cal A M d Z k b r hn hc q t ρ U Y o)
    (x : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (u : Response.Uniform p cal A Λ M (Outer.constant cal A M) d D Z k n) :
    Record w B A M (Outer.constant cal A M) d Z k b r hn hc q t ρ U Y o := by
  obtain ⟨J,sy,y⟩ := m.times
  have idx : r ≤ w.g := y.slot ▸ y.valid.index
  have lane := u.lane r idx x.data x.test
  have comp : Moments.Compatible B A w (Outer.constant cal A M) (labels hn hc) H k J := by
    intro j he pre gov z mz
    rcases y.interval _ he pre gov with mid | ⟨dec,keep⟩
    · exact Moments.flexible lane u.kp (mid mz)
    obtain ⟨i,hi,S,j₀,f,ch,_,hf,_,eq⟩ := m.order.support (v₀:=j) (sy ▸ gov.1)
    have lim := u.bounds r idx i hi
    have wgt := ch.weight hf
    unfold PinMoment.edge at wgt
    rw [Function.comp_apply,eq] at wgt
    exact Outer.admitted_pin lane (y.valid.targets j he pre).1 lim.size.le lim.caps
      wgt keep le_rfl gov.2.2 (dec mz)
  exact ⟨m.order,m.marks,m.angular,Response.readings y.slot sy y.valid comp y.draw,m.roots,m.kind⟩

def locus (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b r : ℕ) (q : Order H)
    (t : Pins.Times n) (ρ : H.verts → ℝ) (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts))
    (o : Bool) (y : State n) : Set (Phases H.verts) :=
  {z | ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = fill y z ∧ Prefix w cal A Λ β ε D Z r H hn hc ∧
    Untriggered w B A (labels hn hc) ∧
    Measurements w cal A M d Z k b r hn hc q t ρ U Y o}

theorem inclusion (u : Response.Uniform p cal A Λ M (Outer.constant cal A M) d D Z k n)
    (read : Ready w cal A Λ β d M n) {y : State n} :
    locus w cal A Λ β d M ε D Z k b r q t ρ U Y o y ⊆
      domain w cal A Λ β d M ε D Z k b r q t ρ U Y o y := by
  rintro z ⟨P,hn,hc,a,h,s,f⟩
  exact ⟨P,hn,hc,a,h,s,f.record ⟨h,read h.input.prior⟩ u⟩

end
end CoulombR12.FixedCoordinates
