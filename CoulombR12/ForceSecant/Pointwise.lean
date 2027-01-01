import CoulombR12.ForceSecant.Ratio

/-! The two denominators are different. Keep the reference distance in the uniform term and the physical distance in the trace term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceSecant
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}
open ForceDetails BulkDetails
variable {f : Fin n → Fin n} {W w L u q r : ℝ}

theorem secant {x y z : R3} {N : ℝ} (np : 0 < N) (up : 0 ≤ u) (dp : 0 ≤ D)
    (q0 : 0 < ‖x-z‖) (d : ‖y-z‖ ≤ u + D)
    (lo : ‖x-z‖ / 2 ≤ ‖x-y‖) (hi : ‖x-y‖ ≤ 2*‖x-z‖) :
    ‖N⁻¹ • coulombK (x-y) - N⁻¹ • coulombK (x-z)‖ ≤
      12*u/(N*‖x-z‖^3) + 96*D/(N*‖x-y‖^3) := by
  have rp := (half_pos q0).trans_le lo
  have sh : ‖(x-y)-(x-z)‖ ≤ u + D := by
    rw [show x-y-(x-z) = -(y-z) by abel,norm_neg]
    exact d
  rw [←smul_sub]
  refine (secant_pointwise_le np (norm_pos_iff.mp rp) (norm_pos_iff.mp q0)
    lo (add_nonneg up dp) sh).trans ?_
  rw [mul_add,add_div]
  refine add_le_add le_rfl ?_
  calc
    _ = 96*D/(N*(2*‖x-z‖)^3) := by ring
    _ ≤ _ := by gcongr

theorem pointwise (p : IsPhysicalSystem B S ω s P) (ju : j ∉ U) (e : j ≠ i)
    (cut : probeD R (P.v i) (fun t => S.U j t ω) t ≤ ‖P.x i t-S.Y j t ω‖)
    (pos : 0 < ‖P.x i t-S.Y j t ω‖)
    (d : ‖P.x j t-S.Y j t ω‖ ≤ u + D) (up : 0 ≤ u) (dp : 0 ≤ D)
    (lo : ‖P.x i t-S.Y j t ω‖/2 ≤ P.r i j t)
    (hi : P.r i j t ≤ 2*‖P.x i t-S.Y j t ω‖) :
    ‖actual P i U j t - star P S ω i R j t‖ ≤
      12*u/((n:ℝ)*‖P.x i t-S.Y j t ω‖^3) + 96*D/((n:ℝ)*P.r i j t^3) := by
  have pn := p.2.2.2.2.1
  rw [actual,ite_eq_left (And.intro ju e),ForceDetails.star,ite_eq_left cut,bulkPairForce,pn]
  exact secant (pn ▸ P.hN : (0:ℝ) < n) up dp pos d lo hi

end
end CoulombR12.ForceSecant
