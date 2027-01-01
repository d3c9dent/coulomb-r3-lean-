import CoulombR12.RepeatHit.Free

/-! Enough space for a physical relaunch after removing the initial time strip. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatHit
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
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}

def hit (N : ℝ) := N^(-(1/20:ℝ))

structure Size (F : FlowData a T) (w : Coordinates.Range) (l n : ℕ) : Prop where
  one : 1 ≤ (n:ℝ)
  travel : factor F w (step F w l+4)*grain n ≤ error n
  small : 3*error n ≤ hit n
  buffer : hit n + Comparison.drift n ≤ Comparison.radius n

theorem size (F : FlowData a T) (w : Coordinates.Range) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, Size F w l n := by
  have pn : 0 ≤ step F w l + 4 := by linarith [CommonPath.step_big F w l]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (Route.constants _ (pn.trans (CommonPath.factor_id F w pn))
      (by norm_num [Primitive.full] : -full.loss < -(0.1:ℝ))),
    tendsto_natCast_atTop_atTop.eventually
      (Route.constants 3 (by norm_num) (by norm_num : -(0.1:ℝ) < -(1/20:ℝ))),
    tendsto_natCast_atTop_atTop.eventually
      (Route.constants 2 (by norm_num) (by norm_num : -(0.03:ℝ) < -(0.0012:ℝ)))] with n nn c d v
  refine ⟨nn,c,d,?_⟩
  rw [two_mul] at v
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_le nn
    (by norm_num : -(1/20:ℝ) ≤ -(0.03:ℝ))) le_rfl).trans v

variable (u : Size F w l n)
include u in
theorem Size.allowed (low : r ≤ step F w l+4) :
    r*grain n ≤ error n := by
  have p := CommonPath.step_big F w l
  exact (mul_le_mul_of_nonneg_right
    (low.trans (CommonPath.factor_id F w (by linarith : 0 ≤ step F w l+4)))
    (Primitive.price_nn full)).trans u.travel

lemma small_here (nn : 1 ≤ (n:ℝ)) : here n ≤ grain n :=
  Real.rpow_le_rpow_of_exponent_le nn (by norm_num [Primitive.full])

lemma lag_hit (nn : 1 ≤ (n:ℝ)) : hit n ≤ VelocityTest.lag n :=
  Real.rpow_le_rpow_of_exponent_le nn (by norm_num)

lemma small_error (nn : 1 ≤ (n:ℝ)) : grain n ≤ error n :=
  Real.rpow_le_rpow_of_exponent_le nn (by norm_num [Primitive.full])

end
end CoulombR12.RepeatHit
