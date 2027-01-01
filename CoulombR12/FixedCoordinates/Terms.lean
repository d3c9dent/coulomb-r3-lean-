import CoulombR12.FixedCoordinates.Prefixes

/-! Inputs for every insertion of a fixed layout. The records of the two measurements use the same discrete choices. -/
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

variable (u : Response.Uniform p cal A Λ M K d D Z k n)
    (x : Prepared w cal A Λ β d M ε D Z r H hn hc)
    (x' : Prepared w cal A Λ β d M ε D Z r H hn hc')
    (f : Record w B A M K d Z k b r hn hc q t ρ U Y o)
    (g : Record w B A M K d Z k b r hn hc' q t ρ U Y o)

include u x x' f g

theorem costs :
    Insertion.Inputs (x.twin x') w cal A Λ k r M K d H q.paths t := by
  have l := u.lane r f.index x.data (x.test)
  have h := u.lane r g.index x'.data (x'.test)
  exact ⟨l,h,f.sheet l u.kp,g.sheet h u.kp,u.compare,u.bounds⟩

theorem forest :
    let c := q.scene r t ρ U Y
    Insertion.Nonpair (x.twin x') w B A r d M H c.L t (edges q.forest \ edges q.R) := by
  intro c
  have l := u.lane r f.index x.data (x.test)
  have h := u.lane r g.index x'.data (x'.test)
  obtain ⟨s,_⟩ := f.gen.record.legal f.gen.sound r t ρ U Y
  have mem (e) (m : e ∈ edges q.forest \ edges q.R) :
      e ∈ q.forest.edgeSet ∧ e ∉ q.R.edgeSet := by
    rwa [Finset.mem_sdiff,edges_iff,edges_iff] at m
  exact ⟨fun e m => edges_iff.mpr (edgeSet_mono (show q.forest ≤ H.coe from deleteEdges_le _)
      (mem e m).1),
    fun e m => Tree.Basis.listed e s.tree (mem e m).1 (mem e m).2,
    fun e m => f.allowed l e (mem e m).1 (mem e m).2,
    fun e m => g.allowed h e (mem e m).1 (mem e m).2,
    fun e m => (f.main e (mem e m).1 (mem e m).2).trans (g.main e (mem e m).1 (mem e m).2).symm⟩

omit u in
theorem paired (a : Along (x.twin x') B A w r H (w.variation Z k b) ε) :
    let c := q.scene r t ρ U Y
    Scheme (x.twin x') H c.L c.R (Tree.ht c.forest c.z) t (w.variation Z k b) B.T ε
      (exponent B w r) (eligible (x.twin x') B A w r) := by
  intro c
  obtain ⟨s,_⟩ := f.gen.record.legal f.gen.sound r t ρ U Y
  exact Response.scheme (T:=x.twin x') s.tree (deleteEdges_le _) f.gen.pairs g.gen.pairs
    ((min_le_left ..).trans x.data.stop)
    (fun j h => le_min (f.times x.data j h) (g.times x'.data j h))
    (fun j h => le_min (f.anchors x.data j h).2 (g.anchors x'.data j h).2) f.tracks a

end
end CoulombR12.FixedCoordinates
