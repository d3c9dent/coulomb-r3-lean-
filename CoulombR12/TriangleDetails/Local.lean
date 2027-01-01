import CoulombR12.TriangleDetails.Slow
import CoulombR12.Probe.Short

/-! At tolerance C p* the local launch price is bounded by a constant times N^(-12/100). Both the square of the time cutoff and the clustered lag are covered. -/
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

open Excisions (gap radius)
open FineGate (delay)

lemma delays (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*delay n ≤ lag n ∧ delay n ≤ gap n ^ 2 ∧ C*radius n ≤ delay n := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    Fan.absorb C (by norm_num : -(0.36:ℝ) < -(1/3:ℝ)-1/100),
    Fan.absorb C (by norm_num : -(48/100:ℝ) < -0.36)] with n nn a b
  have o : 1 ≤ (n:ℝ) := by exact_mod_cast nn
  rw [lag_eq (zero_lt_one.trans_le o),gap,←Real.rpow_mul_natCast (zero_le_one.trans o)]
  exact ⟨a,Real.rpow_le_rpow_of_exponent_le o (by norm_num),b⟩

lemma ratio (np : 0 < N) (C : ℝ) :
    C*radius N / delay N = C*N^(-(12/100:ℝ)) := by
  rw [Excisions.radius,FineGate.delay,mul_div_assoc,←Real.rpow_sub np]
  norm_num

theorem short (G : Density T) (cp : 0 < C) (dn : 0 ≤ D) (l : Branch.Speed Z T D)
    (xc : Continuous X) (x : R3) (yc : Continuous Z) (rp : 0 < R) :
    ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, delay n ≤ δ →
      (volume.prod (roughPinVelocityLaw R)) (soon G X x Z D δ (C*radius n)) ≤
        ENNReal.ofReal (Probe.price G D * (C*(n:ℝ)^(-(12/100:ℝ)))) * ENNReal.ofReal T := by
  filter_upwards [delays C,eventually_gt_atTop (0:ℕ)] with n d₀ nn δ b
  have np : 0 < (n:ℝ) := by exact_mod_cast nn
  have tp : 0 < C*radius n := mul_pos cp (Real.rpow_pos_of_pos np _)
  have pr : 0 ≤ Probe.price G D := by unfold Probe.price; positivity [unitBallVolumeR3_nonneg]
  refine (soon_cost G xc x yc dn l tp (d₀.2.2.trans b) rp).trans ?_
  rw [←ratio np]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left tp.le (Real.rpow_pos_of_pos np _) b) pr)) _

end
end CoulombR12.TriangleDetails
