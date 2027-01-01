import CoulombR12.FineGate.Continuation
import CoulombR12.SlowLaunch.Sweep

/-! Choose the transfer tolerances with constants independent of the particle count and stopped histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FineGate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    (chk : Check F S c d D 0 n)
    (tr : Stopped F w A D₀ Z Λ (monitor F S c d D m n) hn hc x)
    (repr : Represents F k D m) (gr : Grouped F k P H)

open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}

def margin (P : Density T) := 1+7*growth P
def margin₂ (P : Density T) := 1+growth P*(margin P+6)
def sweep (N : ℝ) := N^(-(0.00008:ℝ))
def delay (N : ℝ) := N^(-(0.36:ℝ))
def narrow (N : ℝ) := N^(-(0.005:ℝ))
def far (N : ℝ) := N^(-(0.1:ℝ))
def wide (F : FlowData a T) (w : Coordinates.Range) (D : ℝ) :=
  1+spanR F.base w.β + D

lemma margin_one (P : Density T) : 1 ≤ margin P :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (growth_pos _).le)

lemma margin₂_ge (F : FlowData a T) : margin F.toDensity ≤ margin₂ F.toDensity := by
  have a := le_mul_of_one_le_left (by linarith [margin_one F.toDensity] :
    0 ≤ margin F.toDensity + 6) (growth_one F.toDensity F.origin.2)
  unfold margin₂
  linarith

structure Budget (F : FlowData a T) (w : Coordinates.Range) (n : ℕ) : Prop where
  nn : 1 ≤ (n:ℝ)
  small : (margin F.toDensity+2)*sharp n ≤ fine n
  cheap : (margin F.toDensity+3)*floorV n ≤ sweep n
  lower : (2*spanR F.base w.β + 4)*delay n ≤ (n:ℝ)^(-(1/3:ℝ))*narrow n
  room : (2*margin₂ F.toDensity + 2*spanR F.base w.β + 5)*here n ≤ far n
  pace : (2*spanR F.base w.β + 5)*delay n ≤ here n

theorem budgets (F : FlowData a T) (w : Coordinates.Range) :
    ∀ᶠ n : ℕ in atTop, Budget F w n := by
  filter_upwards [eventually_ge_atTop 1,
    Fan.absorb (margin F.toDensity+2) (by norm_num : -(0.4998:ℝ) < -0.499),
    Fan.absorb (margin F.toDensity+3) (by norm_num : -(0.0001:ℝ) < -0.00008),
    Fan.absorb (2*spanR F.base w.β + 4) (by norm_num : -(0.36:ℝ) < -(1/3:ℝ) + -0.005),
    Fan.absorb (2*margin₂ F.toDensity+2*spanR F.base w.β+5)
      (by norm_num : -(1/5:ℝ) < -0.1),
    Fan.absorb (2*spanR F.base w.β+5) (by norm_num : -(0.36:ℝ) < -(1/5:ℝ))]
    with n hn b₀ b₁ b₂ b₃ b₄
  refine ⟨by exact_mod_cast hn,b₀,b₁,?_,b₃,b₄⟩
  rw [narrow,←Real.rpow_add (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
  exact b₂

lemma paid (C : ℝ) (c : 3*χ ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, C * boxScaleP0 n χ ≤ sharp n := by
  filter_upwards [eventually_ge_atTop 1,
    Fan.absorb C (by linarith only [c] : -(1/2:ℝ)+3*χ < -0.4998)] with n u h
  rw [boxScaleP0,←Real.rpow_add (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
  exact h

structure Sizes (F : FlowData a T) (w : Coordinates.Range)
    (Z χ : ℝ) (k b l n : ℕ) : Prop extends Budget F w n where
  parent : AnchorPath.chart w * boxScaleP0 n χ ≤ sharp n
  free : errorFee F w * boxScaleP0 n χ ≤ sharp n
  shared : fee F w (fee₀ F w Z k b) l * boxScaleP0 n χ ≤ sharp n

theorem sizes (F : FlowData a T) (w : Coordinates.Range) (Z : ℝ) (k b l : ℕ)
    (c : 3*χ ≤ 1/10000) : ∀ᶠ n : ℕ in atTop, Sizes F w Z χ k b l n := by
  filter_upwards [budgets F w,paid (AnchorPath.chart w) c,paid (errorFee F w) c,
    paid (fee F w (fee₀ F w Z k b) l) c] with n a b₀ b₁ b₂
  exact ⟨a,b₀,b₁,b₂⟩

end
end CoulombR12.FineGate
