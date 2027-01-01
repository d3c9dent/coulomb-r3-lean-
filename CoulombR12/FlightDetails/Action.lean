import CoulombR12.Variation.Equality

/-! Directional comparison in the first display after (D). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FlightDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

open Directional (constant m integrand score inequality)
open Variation (Flight)
attribute [local irreducible] Directional.m

/-- The Rayleigh lower bound on a subinterval uses zero extension; no
sign of the infimum is required for the chain of inequalities. -/
theorem action_chain {f u j : ℝ → R3} (F : Flight P f u j a b)
    (bs : b ≤ S) (st : S ≤ T) (k : f b = 0) :
    constant P S * (∫ t in a..b, ‖u t‖^2) ≤
        (∫ t in a..b, ‖u t‖^2 + m P t (f t)) ∧
    (∫ t in a..b, ‖u t‖^2 + m P t (f t)) ≤ (∫ t in a..b, ‖u t‖^2 + ⟪f t,j t⟫) ∧
    (∫ t in a..b, ‖u t‖^2 + ⟪f t,j t⟫) = 0 := by
  have v₀ := F.ha.trans (F.lt.le.trans bs)
  have w := F.arc.extend F.ha bs st F.start k (fun _ h => inequality P v₀ st h)
  have ci : ContinuousOn (fun t => ‖u t‖^2) (Icc a b) := F.cu.norm.pow 2
  have cm := Directional.along P continuousOn_id F.cf (Icc_subset_Icc F.ha F.hb)
  have ca : ContinuousOn (fun t => ‖u t‖^2 + m P t (f t)) (Icc a b) := ci.add cm
  have cj : ContinuousOn (fun t => ‖u t‖^2 + ⟪f t,j t⟫) (Icc a b) := ci.add (F.cf.inner F.cj)
  refine ⟨?_,intervalIntegral.integral_mono_on F.lt.le
    (ca.intervalIntegrable_of_Icc F.lt.le) (cj.intervalIntegrable_of_Icc F.lt.le)
    (fun t ht => add_le_add le_rfl (F.key ht)),F.total.trans (by rw [k,inner_zero_left])⟩
  have e : integrand P (constant P S) f u =
      fun t => (‖u t‖^2 + m P t (f t)) - constant P S * ‖u t‖^2 := by
    funext t
    unfold integrand
    ring
  rw [score,e] at w
  dsimp only at w
  rw [intervalIntegral.integral_sub (ca.intervalIntegrable_of_Icc F.lt.le)
    ((ci.intervalIntegrable_of_Icc F.lt.le).const_mul _),intervalIntegral.integral_const_mul] at w
  exact sub_nonneg.mp w

end
end CoulombR12.FlightDetails
