import CoulombR12.Response.Budget
import CoulombR12.Response.Sample

/-! Uniform numerical and single-history consequences, independent of the two propagation arguments. -/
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

structure Uniform (p : Scales.Tiny w ε) (cal : Calibration B) (A : Graph.Settings)
    (Λ : Finset ℝ) (M K d D Z : ℝ) (k n : ℕ) : Prop where
  large : 3 ≤ n
  kp : 1 ≤ K
  dp : 0 < D
  scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1
  margin : ∀ i : Fin (w.g+1), Margin p cal A M D n i (Nat.le_of_lt_succ i.isLt) scale
  edge : Insertion.Boundary w A D Z ε n
  lane : ∀ l ≤ w.g, ∀ {P : GroupSystem n}, Dates.Ready cal A w.p Λ d M P →
    NoStrictPhysicalLocalTests P (Scales.params w l) B.T A.Tbar A.A →
    Moments.Lane cal A w Λ d M l P
  compare : Moments.Comparison cal A w n
  bounds : Ordering.Bounds w cal A k K d n

theorem uniform (p : Scales.Tiny w ε) (cal : Calibration B) (fine : Mixed.Fine w.p A.ψ)
    (low : Graph.inflation B A.ψ ≤ 1) (zeta : 2*ε < A.ζ)
    (tol : A.ε = cal.tol) (s : Dates.Slots w Λ d)
    (room : Scales.maximum w ≤ min A.κ (10*A.a)) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ M : ℝ, 1 ≤ M → ∀ k : ℕ,
    ∀ᶠ n : ℕ in atTop, Uniform p cal A Λ M (Outer.constant cal A M) d D Z k n := by
  have c := Pruning.charge fine.fine low
  filter_upwards [Insertion.boundary w p.1 zeta] with Z bd D dp M hm k
  filter_upwards [eventually_ge_atTop 3,margins p cal fine.fine hm dp c,
    bd D dp,Moments.all_lanes cal A tol s fine.fine hm,Moments.comparison cal A w fine,
    Ordering.automatic p s room cal k M] with n h a b l m o
  exact ⟨h,(Outer.bound cal A M).1,dp,c,a,b,l,m,o⟩

end
end CoulombR12.Response
