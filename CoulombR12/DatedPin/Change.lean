import CoulombR12.DatedPin.Chart
import CoulombR12.Classical.WindowFlow
import CoulombR12.MarkPins.Arrive

/-! Changing a time while keeping the measured relative velocity fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

def rate (P : Density T) := max 1 P.M * growth P

lemma rate_pos (P : Density T) : 0 < rate P :=
  mul_pos (zero_lt_one.trans_le (le_max_left ..)) (growth_pos P)

lemma translate_change (P : Density T) (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z e : PhasePoint) :
    ‖P.move u s (z+e) - P.move u s z - e‖ ≤ rate P * ‖e‖ * |s-u| := by
  have i (w : PhasePoint) := (((P.rhs_cont u w).integrableOn_Icc (μ:=volume)).mono_set
    (uIcc_subset_Icc hu hs)).intervalIntegrable
  rw [P.move_ode hu hs (z+e),P.move_ode hu hs z,
    show ∀ b c : PhasePoint, z+e+b-(z+c)-e = b-c from fun _ _ => by abel,
    ← intervalIntegral.integral_sub (i (z+e)) (i z)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have h := uIcc_subset_Icc hu hs (uIoc_subset_uIcc ht)
  let x := P.move u t (z+e)
  let y := P.move u t z
  have l : dist x y ≤ growth P * ‖e‖ := by
    refine ((P.move_lipschitz hu h).dist_le_mul (z+e) z).trans ?_
    rw [dist_eq_norm,add_sub_cancel_left]
    exact le_rfl
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm] at l
  change ‖(x.2-y.2,selfField P.f t x.1-selfField P.f t y.1)‖ ≤ _
  rw [Prod.norm_def,rate,mul_assoc]
  exact max_le (((le_max_right ..).trans l).trans
    (le_mul_of_one_le_left (by positivity [growth_pos P]) (le_max_left ..)))
    ((Window.spatial_lip P h _ _).trans (mul_le_mul (le_max_right ..)
      ((le_max_left ..).trans l) (norm_nonneg _) (zero_le_one.trans (le_max_left ..))))

theorem child_change (F : FlowData a T) (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (z e : PhasePoint) :
    dist (child F s z e) (child F u z e) ≤
      growth F.toDensity * (rate F.toDensity * ‖e‖ * |s-u|) := by
  let P := F.toDensity
  have m := translate_change P hu hs (P.move 0 u z) e
  rw [P.move_comp F.origin hu hs,sub_sub] at m
  have g := (P.move_lipschitz hs F.origin).dist_le_mul (P.move 0 s z+e)
    (P.move u s (P.move 0 u z+e))
  rw [P.move_comp hu hs F.origin,dist_comm (P.move 0 s z + e),dist_eq_norm
    (P.move u s (P.move 0 u z+e))] at g
  exact g.trans (mul_le_mul_of_nonneg_left m (growth_pos P).le)

end
end CoulombR12.DatedPin
