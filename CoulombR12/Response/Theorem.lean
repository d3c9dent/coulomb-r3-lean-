import CoulombR12.Response.Injective

/-! R12 p:coordinates reduced to p:diag and p:outside, with the forest chosen before times and with the two kinds of optional removals in separate fibres. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical NNReal Topology Interval RealInnerProductSpace Sym2 ContDiff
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

def CoordinatesOK (F : FlowData a σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b n : ℕ) :=
  ∀ {H : Full n} (r : ℕ) (q : Order H) (t : Pins.Times n) (ρ : H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y : Set (Sym2 H.verts)) (o : Bool) (y : State n),
    let L := (q.scene r t ρ U Y).L
    let X := fibre F w cal₀ A Λ β d M (Outer.constant cal₀ A M) ε D Z k b r q t ρ U Y o y
    InjOn (L.measure y) X ∧
    ∀ x ∈ X, ContDiffAt ℝ ∞ (L.measure y) x ∧ 1/2 ≤ |(fderiv ℝ (L.measure y) x).det|

theorem coordinates_of_propagation (F : FlowData a σ) (p : Scales.Tiny w ε)
    (cal₀ : Calibration F.base) (fine : Mixed.Fine w.p A.ψ)
    (low : Graph.inflation F.base A.ψ ≤ 1) (zeta : 2*ε < A.ζ)
    (tol : A.ε = cal₀.tol) (s : Dates.Slots w Λ d)
    (room : Scales.maximum w ≤ min A.κ (10*A.a)) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ M : ℝ, 1 ≤ M → ∀ k b : ℕ,
    ∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
      DiagonalEstimate F w cal₀ A Λ β d M ε D Z (w.variation Z k b) n →
      OutsideEstimate F w cal₀ A Λ β d M ε D Z n →
      CoordinatesOK F w cal₀ A Λ β d M ε D Z k b n := by
  filter_upwards [uniform p cal₀ fine low zeta tol s room] with Z use D dp M hm k b
  filter_upwards [use D dp M hm k] with n u β dg fb H
  exact injective (H:=H) u dg fb

theorem enters (x : Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (gen : Ordering.Generated w F.base A k r hn hc q)
    {y : State n} {z : Phases H.verts} (input : history P 0 = fill y z)
    (hi : J.slot = r) (sync : J.sync = q.paths)
    (req : Dates.Valid F.base A w (labels hn hc) H b J)
    (compat : Moments.Compatible F.base A w K (labels hn hc) H k J)
    (ht : t ∈ Dates.admitted F.base A w (labels hn hc) H k b d M Z J hn)
    (root : ∀ j, q.z j = j → ρ j ∈ Icc 0 P.t₁)
    (ask : Insertion.Chosen F.base A w H q.π hn hc o) :
    let U := {j | j ∈ H.edgeSet ∧ Marks.marked F.base A.ψ (labels hn hc j)}
    let Y := {e | e ∈ q.forest.edgeSet ∧ e ∉ q.R.edgeSet ∧
      Moments.matched F.base A (Scales.params w r) (edge H hn hc e)}
    z ∈ fibre F w cal₀ A Λ β d M K ε D Z k b r q t ρ U Y o y :=
  ⟨P,hn,hc,input,x,gen,
    fun _ m => ⟨fun j => ⟨m,j⟩,And.right⟩,
    fun _ m h => ⟨fun j => ⟨m,h,j⟩,fun i => i.2.2⟩,readings hi sync req compat ht,root,ask⟩

end
end CoulombR12.Response
