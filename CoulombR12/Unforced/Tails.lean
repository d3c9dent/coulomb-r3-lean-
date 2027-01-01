import CoulombR12.Flight.Hit

/-! One-sided Kepler tails also apply when the measuring time is outside the positive interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unforced
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open TreeVolume
open Primitive (Signal Accurate full)
open Flight (Billed)
open Comparison (region bound)
open LaunchTest (actual ordinary fine coarse test)
open scoped Interval
variable {p : RoughPin} {z : PhasePoint} {g : ℝ → R3} {P : Density T}
    {τ Q y₀ u ξ : ℝ} {U : Pins.Calibration} {K₀ : KeplerSolution}
    {r₀ : LocalEdge B} {H : Force T}
attribute [local irreducible] Force.go

structure Ends (T N C τ : ℝ) (g : ℝ → R3) : Prop where
  left : ∀ t ∈ Icc 0 T, t ≤ τ - Kick.step N →
    (∫ r in uIoc 0 t, ‖g r‖) ≤ C * Kick.step N
  right : ∀ t ∈ Icc 0 T, τ + Kick.step N ≤ t →
    (∫ r in uIoc T t, ‖g r‖) ≤ C * Kick.step N

lemma idle (T : ℝ) (p : 0 ≤ C) (n : ℕ) :
    Ends T n C 0 (0 : ℝ → R3) := by
  have a : 0 ≤ C*Kick.step n := by unfold Kick.step;positivity
  constructor <;> intro t _ _ <;> simpa using a

variable {N R : ℝ}
lemma Ends.neg (v : Ends T N C τ g) : Ends T N C τ (-g) := by
  constructor
  · intro t m r;simpa only [Pi.neg_apply,norm_neg] using v.left _ m r
  intro t m r;simpa only [Pi.neg_apply,norm_neg] using v.right _ m r

theorem one_sided (ray : Kick.Ray N T U R Q p K₀) (b : Kick.Enough U M R C) :
    Ends T N C (Kick.anchor p) (Kick.force N T p) := by
  have np := ray.launch.fit.1
  have n : 0 < Kick.step N := Real.rpow_pos_of_pos np _
  have a := Kick.at_pin ray.launch.fit
  have l : Kick.loss U R * Kick.step N ≤ C * Kick.step N :=
    mul_le_mul_of_nonneg_right (by linarith [b.tai,b.cp]) n.le
  have k := (Kick.force_int N T p).norm
  constructor
  · intro t m r
    have z : Kick.step N ≤ Kick.anchor p := by linarith [m.1]
    have hp := sub_nonneg.mpr z
    rw [uIoc_of_le m.1]
    refine (setIntegral_mono_set k.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
      (Ioc_subset_Ioc (le_refl 0) r).eventuallySubset).trans ?_
    rw [ray.launch.slice (left_mem_Icc.mpr (a.1.trans a.2)) ⟨hp,by linarith [a.2]⟩ hp]
    exact (ray.left z).2.trans l
  intro t m r
  have z := r.trans m.2
  have hp := add_nonneg a.1 n.le
  rw [uIoc_of_ge m.2]
  refine (setIntegral_mono_set k.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Ioc_subset_Ioc r (le_refl T)).eventuallySubset).trans ?_
  rw [ray.launch.slice ⟨hp,z⟩ (right_mem_Icc.mpr (a.1.trans a.2)) z]
  exact (ray.right z).2.trans l

end
end CoulombR12.Unforced
