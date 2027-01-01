import CoulombR12.TriangleDetails.Gap
import CoulombR12.SlowLaunch.Sweep

/-! Separate the true slow encounter at N^(-10 ud) and pay for the corresponding full-phase sweep at a fixed launch date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TriangleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Orbit
open Returns Probe Exceptional
open CoulombR3.Section2.Background
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open LaunchTest (fine tolerance)
open scoped RealInnerProductSpace
attribute [local irreducible] Density.move
variable {n : ℕ} {a T C N L r p q R Q D c d s t : ℝ} {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {X Y : ℝ → PhasePoint} {Z : ℝ → R3} {P : GroupSystem n} {i j k : Fin n}

def slow (N : ℝ) := N^(-10*ud)
def fast (N : ℝ) := N^(-(1/2:ℝ)+Fan.α₀+10*ud)

theorem dichotomy (nn : 1 ≤ (n:ℝ)) (w : P.r i k t * P.qScale i k t ≤
    (n:ℝ)^(-(1/2:ℝ)+Fan.α₀)) (b : P.r i k t ≤ (n:ℝ)^(-(1/5:ℝ))) :
    dist (history P t i) (history P t k) ≤ slow n ∨ P.r i k t ≤ fast n := by
  by_cases l : ‖P.vRel i k t‖ ≤ slow n
  · left
    rw [dist_eq_norm,Prod.norm_def]
    exact max_le (b.trans (Real.rpow_le_rpow_of_exponent_le nn (by norm_num [ud]))) l
  right
  have a : slow n ≤ P.qScale i k t :=
    le_min (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num [ud]))
      (((le_of_not_ge l).trans (le_add_of_nonneg_left
        (show 0 ≤ P.r i k t from norm_nonneg _))).trans
          (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))))
  have k₀ := zero_lt_one.trans_le nn
  apply le_of_mul_le_mul_right _ (show 0 < slow n from Real.rpow_pos_of_pos k₀ _)
  refine (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans (w.trans_eq ?_)
  rw [fast,slow,←Real.rpow_add k₀]
  ring_nf

open Asymptotics

lemma fast_small (C : ℝ) : (fun n : ℕ => C * fast n) =o[atTop] (fun n => scale n) := by
  exact OrdinaryPins.term (by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀,ud] :
    -(1/2:ℝ)+Fan.α₀+10*ud < -0.4992) C

theorem slow_slice {G : Density T} (yc : Fork.Parent T D Y) (ha : a ∈ Icc 0 T)
    (nn : 1 ≤ N) (X : ℝ → PhasePoint) (R : ℝ) :
    roughPinVelocityLaw R (Prod.mk a ⁻¹' SlowLaunch.meet G X Y (slow N)) ≤
      ENNReal.ofReal (SlowLaunch.price G D * N^(-10*ud)) :=
  SlowLaunch.slice yc ha (Real.rpow_pos_of_pos (zero_lt_one.trans_le nn) (-10*ud))
    (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num [ud])) X G R

end
end CoulombR12.TriangleDetails
