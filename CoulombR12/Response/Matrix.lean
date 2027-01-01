import CoulombR12.Response.Pair
import CoulombR12.Response.Estimates

/-! The common-prefix matrix for two stopped orbits satisfies the determinant and response conclusions under the diagonal and exterior estimates. -/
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
    (diag : DiagonalEstimate F w cal₀ A Λ β d M ε D Z (w.variation Z k b) n)
    (outer : OutsideEstimate F w cal₀ A Λ β d M ε D Z n)

include u x x' f g diag outer

theorem matrix (out : ∀ i ∉ H.verts, history P 0 i = history Q 0 i) :
    let c := q.scene r t ρ U Y
    let T := x.twin x'
    c.L.Fits (duration P Q) ∧
    c.L.Bound T.ha T.whole ((n:ℝ)^((Scales.params w r).chi/500)) ∧
    1/2 ≤ |(c.L.matrix T.ha T.whole).det| := by
  intro c T
  have eq := common_flags u x x' f g out
  have grid := paired x x' f g (diag T H x x' eq r f.index)
  obtain ⟨R,rh,fb⟩ := outer T H x x' eq out
  have ct := control (T:=T) fb
    ((min_le_left ..).trans (x.data.stop.trans F.base.hT_le_one))
  have a := u.margin ⟨r,Nat.lt_succ_of_le f.index⟩
  obtain ⟨s,l⟩ := f.gen.record.legal f.gen.sound r t ρ U Y
  obtain ⟨_,v⟩ := g.gen.record.legal g.gen.sound r t ρ U Y
  have bind := wiring (T:=T) (w:=w) (r:=r) s.tree f.gen.pairs
  have sz : (edges q.R).card ≤ w.g := by
    rw [f.gen.pairs]
    exact Insertion.pair_count x.chosen r
  have ref := reference grid sz p p.1.le f.index u.scale q.π.count
  have lad : Insertion.Ladder T w cal₀ A Λ k r M K d H q.paths t c.L q.R q.forest
      (Insertion.powers p f.index u.scale) (2*w.g:ℕ) (toll w.J) :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,a.bands,costs u x x' f g,a.added,bind,
      ⟨_,s.tree.rooted⟩,grid.fit⟩
  exact ⟨grid.fit,Insertion.det_bound lad s.erased s.conv l v f.extra g.extra s.sub ref
    (forest u x x' f g) ct rh (u.edge x.data x.chosen).missing
    (u.edge x'.data x'.chosen).missing (Insertion.graph_size u.dp x.chosen) a.stop⟩

end
end CoulombR12.Response
