import CoulombR12.RoughError.Budget

/-! Changing the numerical error allowance leaves the stopped tree, its signals and all trajectories identical. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RoughError
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Primitive Returns
open scoped Interval
open Asymptotics
variable {N D G : ℝ}
set_option synthInstance.maxSize 8192

open Probe Exceptional SimpleGraph
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n : ℕ} {a T R C L s t K : ℝ} {F : FlowData a T}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ} {w₀ : Targets}
  {l : Primitive.Level} {M : ℝ}
open Route Comparison
variable {V : Type u} [Fintype V] [DecidableEq V] {σ : V → Fin n}
  {b : Frame V a T} {p : V → RoughPin}
attribute [local irreducible] Primitive.price

lemma lift (e : l.threshold = reduced.threshold)
    (h : Play reduced B F u₀ b σ p C D t) : Play l B F u₀ b σ p C D t := by
  refine ⟨h.field,h.valid,?_,h.time,h.root⟩
  intro v
  simpa only [Signal,Primitive.high,e] using h.signal v

lemma small (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M K L : ℝ) :
    ∀ᶠ n : ℕ in atTop, bound F r₁ u₀ M K L n ≤ 1 := by
  filter_upwards [(negligible F r₁ u₀ M K L).bound one_pos,eventually_ge_atTop (1:ℕ)]
    with n e hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have y : 0 ≤ Route.coarse n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have u : Route.coarse n ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos np (by norm_num [Route.h₀])
  rw [one_mul,Real.norm_of_nonneg y] at e
  rw [Real.norm_eq_abs] at e
  exact (le_abs_self _).trans (e.trans u)

end
end CoulombR12.RoughError
