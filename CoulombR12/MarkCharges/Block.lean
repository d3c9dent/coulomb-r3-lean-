import CoulombR12.Measured.Weight

/-! The two block volume estimates before any cancellation or coarsening of speed powers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Orbit Passages Returns Measured
open Passages.Angles (Calibration)
open Initial (ud lag)
variable {n : ℕ} {a σ u Q P R M D C K v : ℝ} {F : FlowData a σ}
    {A : Graph.Settings} {J : Set PhasePoint} {z : PhasePoint}
    {w : Coordinates.Range} {cal : Calibration F.base}
set_option synthInstance.maxSize 8192

def slowFactor (F : FlowData a σ) (C R : ℝ) :=
  LaunchTest.capConstant F.toDensity (lag F) * ((1+2*growth F.toDensity)*C)^2 * R^4

def fastFactor (F : FlowData a σ) (C R : ℝ) :=
  8*unitBallVolumeR3*((1+2*growth F.toDensity)*C)^2*(2*growth F.toDensity*R) /
    min (lag F/4) 1

def blockPrice (F : FlowData a σ) (C R P Q : ℝ) (n : ℕ) :=
  if Q ≤ (n:ℝ)^(-ud) then slowFactor F C R * (P^2*Q^4)
  else fastFactor F C R * (P^2*Q*LaunchTest.tolerance n)

theorem slow (F : FlowData a σ) (C R P Q : ℝ) :
    MarkPins.first F (C*P) (R*Q) = slowFactor F C R * (P^2*Q^4) := by
  unfold MarkPins.first MarkPins.widen slowFactor
  ring

theorem fast (F : FlowData a σ) (n : ℕ) (C R P Q : ℝ) :
    MarkPins.fast F n (C*P) (R*Q) = fastFactor F C R * (P^2*Q*LaunchTest.tolerance n) := by
  unfold MarkPins.fast MarkPins.widen fastFactor LaunchTest.speed
  ring

theorem phase (h : ∃ H H' L D, J ⊆ H ∧ Initial.Parent F H H' L D 1 n z)
    (hu : u ∈ Icc 0 σ) (cp : 0 < C) (rp : 1 ≤ R) (qp : 0 < Q) (pp : 0 < P)
    (g : (n:ℝ)^(-ud) < Q → Fast F A n Q (C*P)) :
    volume (MarkPins.block F J (C*P) (R*Q) u z) ≤ ENNReal.ofReal (blockPrice F C R P Q n) := by
  unfold blockPrice
  split
  · rw [← slow]
    exact MarkPins.block_ordinary _ _ hu (mul_pos cp pp) (mul_pos (zero_lt_one.trans_le rp) qp)
  next big =>
    obtain ⟨_,_,_,_,sub,parent⟩ := h
    have a₀ := g (lt_of_not_ge big)
    rw [← fast]
    exact MarkPins.block_improved hu (mul_pos cp pp) (a₀.gap.trans_le
      (le_mul_of_one_le_left qp.le rp)) sub parent a₀.room

end
end CoulombR12.MarkCharges
