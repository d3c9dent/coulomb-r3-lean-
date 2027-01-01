import CoulombR12.RoughError.Same

/-! Realize the original principal term times two logarithms for the same comparison trajectories at every vertex and on the whole signed prefix. -/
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

theorem actual (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M : ℝ)
    (kp : 0 ≤ K) (lp : 0 ≤ L) :
    ∃ A : ℝ, 0 < A ∧
    (fun n : ℕ => A*(Real.log n)^2 * principal n) =o[atTop] (fun n => Route.coarse n) ∧
    ∀ᶠ n : ℕ in atTop,
    ∀ {B : GroupSystem n} {w₀ : Targets} {D₀ Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n},
      Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x →
      Graph.Start F.base r₁ r₁.c u₀.ψ (trial F.extended n) x.val →
      r₁.δ' ≤ r₁.p.deltaStar → Graph.Terminal r₁ D₀ Z n →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {σ : V → Fin n}
      {b : Frame V a T} {p : V → RoughPin} {C D t R : ℝ},
      Play reduced B F u₀ b σ p C D t → Tracks b p M R → R ≤ K*Real.log n →
      0 ≤ C → 0 ≤ D → D ≤ L*Primitive.price full n →
      Outcome b B σ p (A*(Real.log n)^2 * principal n) (Primitive.cap F C) := by
  refine ⟨_,coeff_pos F r₁ u₀ M kp lp,negligible F r₁ u₀ M K L,?_⟩
  filter_upwards [admissible F r₁ u₀,small F r₁ u₀ M K L]
    with n data max₁ B w₀ D₀ Z Λ hn hc x h start delta term V fin dec σ b p C D t R play tr depth cp dn slip
  obtain ⟨l,e,y,acc⟩ := data
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have d := slip.trans (mul_le_mul_of_nonneg_left (transfer (l:=l) np) lp)
  exact Primitive.accuracy h (lift e play) (acc h start delta term) tr dn start
    (fine F r₁ u₀ M kp hn y) depth d cp max₁

end
end CoulombR12.RoughError
