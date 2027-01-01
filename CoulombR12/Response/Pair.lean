import CoulombR12.Response.Reading
import CoulombR12.Response.Uniform

/-! The two orbits give a common test for the marked and angular edges and the two independent sheets of pin estimates. -/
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
variable {p : Scales.Tiny w ε}
    (u : Uniform p cal₀ A Λ M K d D Z k n)
    (x : Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (x' : Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Record w F.base A M K d Z k b r hn hc q t ρ U Y o)
    (g : Record w F.base A M K d Z k b r hn hc' q t ρ U Y o)

include x x' in
theorem Sample.twin : Twin P Q := ⟨hn,x.physical,x'.physical⟩

include u x x' f g

theorem common_flags (out : ∀ i ∉ H.verts, history P 0 i = history Q 0 i) :
    flags F.base A.ψ (labels hn hc) = flags F.base A.ψ (labels hn hc') := by
  have a := u.lane r f.index x.data (x.tests r f.index)
  exact Insertion.fixed_flags (x.twin x') out
    (Insertion.complete (u.edge x.data x.chosen) x.data (epsilon p) a.tiny)
    (Insertion.complete (u.edge x'.data x'.chosen) x'.data (epsilon p) a.tiny)
    (fun j m => (f.dist j m).trans (g.dist j m).symm)

theorem costs :
    Insertion.Inputs (x.twin x') w cal₀ A Λ k r M K d H q.paths t := by
  have l := u.lane r f.index x.data (x.tests r f.index)
  have h := u.lane r g.index x'.data (x'.tests r g.index)
  exact ⟨l,h,f.sheet l u.kp,g.sheet h u.kp,u.compare,u.bounds⟩

theorem forest :
    let c := q.scene r t ρ U Y
    Insertion.Nonpair (x.twin x') w F.base A r d M H c.L t (edges q.forest \ edges q.R) := by
  intro c
  have l := u.lane r f.index x.data (x.tests r f.index)
  have h := u.lane r g.index x'.data (x'.tests r g.index)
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
theorem paired (a : Along (x.twin x') F.base A w r H (w.variation Z k b) ε) :
    let c := q.scene r t ρ U Y
    Scheme (x.twin x') H c.L c.R (Tree.ht c.forest c.z) t (w.variation Z k b) F.base.T ε
      (exponent F.base w r) (eligible (x.twin x') F.base A w r) := by
  intro c
  obtain ⟨s,_⟩ := f.gen.record.legal f.gen.sound r t ρ U Y
  exact scheme (T:=x.twin x') s.tree (deleteEdges_le _) f.gen.pairs g.gen.pairs
    ((min_le_left ..).trans x.data.stop)
    (fun j h => le_min (f.times x.data j h) (g.times x'.data j h))
    (fun j h => le_min (f.anchors x.data j h).2 (g.anchors x'.data j h).2) f.tracks a

end
end CoulombR12.Response
