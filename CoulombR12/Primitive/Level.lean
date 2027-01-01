import CoulombR12.Rays.Emission
import CoulombR3.Section3.RestoreRho

/-! A uniform trace estimate for the full and reduced comparison forces. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}

structure Level where
  threshold : ℝ
  loss : ℝ
  hard : 7/10 ≤ threshold
  pos : 0 < loss
  max : loss ≤ 1/8
  slack : threshold + 2*loss < 1

def full : Level where
  threshold := 7/10
  loss := 1/8
  hard := le_rfl
  pos := by norm_num
  max := le_rfl
  slack := by norm_num

def reduced : Level where
  threshold := 1-Monitor.h₀
  loss := Monitor.h₀/3
  hard := by norm_num [Monitor.h₀]
  pos := by norm_num [Monitor.h₀]
  max := by norm_num [Monitor.h₀]
  slack := by norm_num [Monitor.h₀]

def price (l : Level) (N : ℝ) := N ^ (-l.loss)
def cost (l : Level) (r₁ : Coordinates.Range) (N : ℝ) := (2 + 2*bulkK0 r₁.β)*price l N

lemma price_nn (l : Level) : 0 ≤ price l n := Real.rpow_nonneg (by positivity) _
lemma cost_nn (l : Level) (r₁ : Coordinates.Range) : 0 ≤ cost l r₁ n := by
  exact mul_nonneg (by positivity) (price_nn _)

lemma trace_light (l : Level) (cp : 0 < C) (ap : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℝ, r ≤ (n:ℝ)^l.threshold →
      C * Real.sqrt (D*Real.log n*r/n) ≤ price l n := by
  have q : 0 < 1 - 2*l.loss - l.threshold := by linarith [l.slack]
  obtain ⟨n₀,v⟩ := bulk_exists_log_pow_le_rpow q 1 (C^2*D) (by positivity)
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3] with n hn n3 r h
  have n1 : (3:ℝ) ≤ n := by exact_mod_cast n3
  have np : 0 < (n:ℝ) := by linarith
  have a := v _ hn
  rw [pow_one] at a
  have lp := log_pos_of_three_le n1
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) np.le)) cp.le) ?_
  rw [← Real.sqrt_sq cp.le,← Real.sqrt_mul (sq_nonneg C),Real.sqrt_le_iff]
  refine ⟨price_nn _,?_⟩
  unfold price
  rw [← Real.rpow_mul_natCast np.le]
  calc
    _ = C^2*D*Real.log n * (n:ℝ)^l.threshold/n := by ring
    _ ≤ (n:ℝ)^(1 - 2*l.loss - l.threshold) * (n:ℝ)^l.threshold/n := by gcongr
    _ = _ := by
      rw [← Real.rpow_add np,← Real.rpow_sub_one np.ne']
      congr 1; push_cast; ring

end
end CoulombR12.Primitive
