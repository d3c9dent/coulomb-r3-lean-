import CoulombR12.LaunchRules.Data
import CoulombR12.Monitor.Bounds

/-! An individual witness can be a physical stopped history from the same monitor selected by the joint estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)

open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open Returns (Weights Threshold growth growth_pos)
open Exceptional (domainSize domain_pos)
open Comparison (region bound monitor)
open FreeLaunch (Rules half Target FollowsPrefix)
variable {W₀ : Weights} {c : ℝ} {m : ℕ} {S : Threshold W₀ (Initial.law F.extended)}

open CoulombR3.Section2.Particles CoulombR3.Section3.Orbit
open Passages
open Integrals (Parameters)
variable {r₁ : Coordinates.Range} {u₀ : Graph.Settings} {M₀ : ℕ}
  {G : ∀ l, Set (State l)}
  (g : Parameters F S r₁ u₀ c d D m M₀ G) (cp : 1 ≤ C) (h : Fits F S C c n)

open CoulombR3.Section4.Marginal (Free)
variable {B : GroupSystem n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
  {D₀ Z : ℝ} {Λ : Finset ℝ} {X : Free n}

theorem follows (o : Monitor.Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc X)
    (l : Fin n) (hs : s ≤ B.t₁)
    (near : ∀ t ∈ Icc 0 B.t₁,
      dist (LaunchTest.ordinary F.toDensity x t) (B.x l t) ≤ radius F n) :
    FollowsPrefix (rules g cp h) x s := by
  refine ⟨LaunchTest.actual F.origin.2 l X,B.t₁,o.first.mem,hs,?_,(o.launch l).1⟩
  intro t ht
  rw [o.actual l ht]
  exact near t ht

theorem actual (i j : Bin n C)
    (hs : FreeLaunch.date (a:=a) (T:=T) i s)
    (ht : FreeLaunch.date (a:=a) (T:=T) j t)
    (o : Monitor.Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc X)
    (l : Fin n) (sp : s ≤ B.t₁)
    (near : ∀ u ∈ Icc 0 B.t₁,
      dist (LaunchTest.ordinary F.toDensity x u) (B.x l u) ≤ radius F n)
    {y₀ : PhasePoint} (k : y₀ ∈ Initial.inner F S n) (e : dist y y₀ ≤ (c/2)*S.s n)
    (hz : ‖z‖ ≤ bound F c) :
    FreeLaunch.admitted (rules g cp h) i j x y z s t :=
  by_prefix g cp h i j hs ht (fun _ _ _ => ⟨⟨y₀,k,e⟩,hz,follows g cp h o l sp near⟩)

end
end CoulombR12.LaunchRules
