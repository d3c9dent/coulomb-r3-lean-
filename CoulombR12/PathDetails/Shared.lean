import CoulombR12.PathDetails.Speed
import CoulombR12.Fan.Remote
import CoulombR12.AngleDetails.Powers

/-! Apply the two-hit launch test to the shared independent vertex at the manuscript radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
variable {N K c s p Q τ a b L R C A B D d x y z : ℝ}
set_option synthInstance.maxSize 8192

open Returns Exceptional CoulombR3.Section2.Background
open Initial (ud regularity)
variable {T : ℝ} {F : FlowData a T} {J U : Set PhasePoint} {X Z : ℝ → PhasePoint}

theorem shared (np : 0 < N) (hs : s ∈ Icc 0 T) (hR : F.extended.C0+F.extended.Emax ≤ R)
    (hb : 0 < b) (hx : Track s b R X) (small : b*N^ud ≤ d/4)
    (w : Fan.Launch F J s (b*N^ud) R d (N^(-regularity)) X Z)
    (i : ∀ y ∈ U, supported F.extended y ∧ y ∈ J ∧ ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s,
      d ≤ |u-t| ∧ aim X F.extended (b*N^ud) y t ∧ aim Z F.extended (b*N^ud) y u) :
    (Initial.law F.extended).real U ≤ remoteCoeff F.extended R * b^2 * N^(2*ud-regularity) :=
  (remote hs hR hb hx (by positivity : 0 < b*N^ud) small w i).trans_eq
    (lag_cost (remoteCoeff F.extended R) b np)

theorem finer :
    (fun n : ℝ => Fan.scale n * n^ud) =o[atTop] (fun n => n^(-(499/1000:ℝ))) := by
  have h : -(1/2:ℝ)+3*γ₀+ud < -(499/1000:ℝ) := by norm_num [γ₀,ud]
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with n np
    exact fun e => ((Real.rpow_pos_of_pos np _).ne' e).elim
  refine (AngleDetails.goes 0 (sub_pos.mpr h)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n np
  dsimp only [Fan.scale]
  rw [pow_zero,one_mul,neg_sub,Real.rpow_sub np,Real.rpow_add np]

end
end CoulombR12.PathDetails
