import CoulombR12.Restore.Duo

/-! Derive every history-dependent input from the measurement records on each side. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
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
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

structure Uniform (p : Scales.Tiny w ε) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (M K d D Z η : ℝ) (k n : ℕ) : Prop where
  reg : ExteriorBounds.Regime w cal A
  data : Response.Uniform p cal A Λ M K d D Z k n
  large : Scales.maximum w ≤ η
  small : w.γ < η
  allReady : AllReady F w cal A Λ d M ε D Z η n
  cost : Extra w cal A n
  thresh : ExteriorBounds.Thresh cal w A n


/-- The exterior dates may all vary. Inside the region the actual dates
and the anchors of paired edges must agree. -/
structure Together (q : Order H) (r : ℕ) (t t' : Pins.Times n) (ρ ρ' : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (V : Set H.verts) : Prop where
  same : ∀ x ∈ V, ∀ y ∈ V, H.Adj x y → t s(x.val,y.val) = t' s(x.val,y.val)
  pairs : ∀ x ∈ V, ∀ y ∈ V, q.R.Adj x y →
    (q.scene r t ρ U Y).L.anchor x = (q.scene r t' ρ' U Y).L.anchor x

variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {V : Set H.verts}
variable {p : Scales.Tiny w ε} (v₀ : Uniform p F cal₀ A Λ M K d D Z η k n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (h' : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w F.base A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
include v₀ h h' f g

theorem assemble_on (agree : Together q r t t' ρ ρ' U Y₀ V) :
    Duo w cal₀ A Λ M K d D Z η k b (q.scene r t ρ U Y₀) (h.twin h') V := by
  let T := h.twin h'
  let c := q.scene r t ρ U Y₀
  have l := v₀.data
  obtain ⟨s,x⟩ := f.gen.record.legal f.gen.sound r t ρ U Y₀
  obtain ⟨_,y⟩ := g.gen.record.legal g.gen.sound r t ρ U Y₀
  obtain ⟨s',_⟩ := g.gen.record.legal g.gen.sound r t' ρ' U Y₀
  have inc : q.forest ≤ H.coe := deleteEdges_le _
  have small := (slack p f.index l.scale).1.le.trans v₀.large
  have fit : c.L.Fits P.t₁ := s.tree.fits h.data.date.le
    (fun j m => (f.anchors h.data j m).2) (fun _ _ m => f.times h.data _ (inc m))
  have fit' : (q.scene r t' ρ' U Y₀).L.Fits Q.t₁ := s'.tree.fits h'.data.date.le
    (fun j m => (g.anchors h'.data j m).2) (fun _ _ m => g.times h'.data _ (inc m))
  have l₁ := l.lane r f.index h.data (h.tests r f.index)
  have l₂ := l.lane r g.index h'.data (h'.tests r g.index)
  refine ⟨curvature F,actual h,actual h',l.dp,v₀.large,v₀.small,s,f.tracks,?_,?_,
    Insertion.graph_size l.dp h.chosen,?_,⟨l₁,l₂,local_sheet (f.sheet l₁ l.kp)
      (fun _ _ _ _ _ => rfl),local_sheet (g.sheet l₂ l.kp) agree.same,l.compare,l.bounds⟩,
    x,y,f.main,?_,?_,
    ExteriorBounds.matching h.data v₀.reg.tol v₀.thresh v₀.reg.narrow (ExteriorBounds.single h),
    v₀.reg.tol,⟨o,f.extra,g.extra⟩,v₀.cost,v₀.allReady h,v₀.allReady h',
    outside h.data (l.edge h.data h.chosen) small,outside h'.data (l.edge h'.data h'.chosen) small⟩
  · intro i hi j hj m
    exact le_min (f.times h.data _ m) ((agree.same i hi j hj m).trans_le (g.times h'.data _ m))
  · intro i hi j hj m
    exact le_min (fit i) ((agree.pairs i hi j hj m).trans_le (fit' i))
  · change (edges q.R).card ≤ w.g
    rw [f.gen.pairs]
    exact Insertion.pair_count h.chosen r
  · intro i hi j hj he m
    have a := f.allowed l₁ s(i,j) he m
    have a' := g.allowed l₂ s(i,j) he m
    have eq : t (embedEdge H s(i,j)) = t' (embedEdge H s(i,j)) :=
      agree.same i hi j hj (inc he)
    rw [←eq] at a'
    exact ⟨a,a',(f.main s(i,j) he m).trans (g.main s(i,j) he m).symm⟩
  intro i j ij
  change q.R.Adj i j at ij
  have ij' := ij
  rw [f.gen.pairs] at ij
  rw [g.gen.pairs] at ij'
  exact ⟨(Pruning.pairs_iff.mp ij).2,(Pruning.pairs_iff.mp ij').2⟩

omit g in
theorem assemble (g₀ : Response.Record w F.base A M K d Z k b r hn hc' q t ρ U Y₀ o)
    (V : Set H.verts) :
    Duo w cal₀ A Λ M K d D Z η k b (q.scene r t ρ U Y₀) (h.twin h') V :=
  assemble_on v₀ h h' f g₀ ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

end
end CoulombR12.Restore
