import CoulombR12.CoarseDetails.Fees

/-! The same coefficient works on the whole signed prefix for every label in every admitted tree. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CoarseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section2.Background
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Returns Probe Exceptional Passages Monitor Sync Passages.Angles Route
open Primitive PinMoment
variable {n : ℕ} {a T D R C L N t s K M : ℝ} {F : FlowData a T}
  {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}
  {i : Fin n} {V : Type u} [Fintype V] [DecidableEq V]
  {p : V → RoughPin} {b : Frame V a T} {σ : V → Fin n}
  {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
  {g : ℝ → R3} {d : ℝ}
set_option synthInstance.maxSize 8192
attribute [local irreducible] Density.move Force.go

theorem uniform (F : FlowData a T) (r₁ : Coordinates.Range) (M : ℝ)
    (kp : 0 ≤ K) (lp : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, d ≤ 1/8 →
      factor F r₁ M K L * Real.log n * scale n d ≤ (n:ℝ)^(-(1/10:ℝ)) := by
  have cn := factor_nn F r₁ M kp lp
  filter_upwards [eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (Route.absorb (2*factor F r₁ M K L) 1 (by positivity)
      (show -(1/8:ℝ) < -(1/10:ℝ) by norm_num))] with n n₃ b d dh
  have n3 : (3:ℝ) ≤ n := by exact_mod_cast n₃
  have ln := (log_pos_of_three_le n3).le
  rw [Real.rpow_one] at b
  refine (mul_le_mul_of_nonneg_left (scale_bound n3 dh) (mul_nonneg cn ln)).trans
    (le_trans (le_of_eq ?_) b)
  ring

include h in
theorem signed (w : Play full B F u₀ b σ p C D t) (acc : Accurate full F r₁ u₀ B)
    (tr : Tracks b p M R) (kp : 0 ≤ K) (lp : 0 ≤ L) (rg : R ≤ K*Real.log n)
    (dn : 0 ≤ D) (dg : D ≤ L*boxScaleP0 n d) (y : V) (hs : s ∈ Icc (-a) B.t₁) :
    ‖(Primitive.phase B (σ y) s).1-(b.run p y s).1‖ +
      ‖(Primitive.phase B (σ y) s).2-(b.run p y s).2‖ ≤
      factor F r₁ M K L * Real.log n * scale n d := by
  exact (whole h w acc tr dn y hs).trans
    (fees F r₁ M (by exact_mod_cast hn) kp lp
      ((Nat.cast_nonneg _).trans (tr y).1) rg dn dg)

end
end CoulombR12.CoarseDetails
