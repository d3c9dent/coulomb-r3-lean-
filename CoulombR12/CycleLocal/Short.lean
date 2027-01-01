import CoulombR12.CycleLocal.Region

/-! Pointwise squared-transition estimate with exact cancellation of both position scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLocal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}

def fee (R : ℝ) := R * (15/14:ℝ)^3 / unitBallVolumeR3^2

lemma fee_pos (rp : 0 < R) : 0 < fee R := by
  have := IntervalBackground.unitBallVolumeR3_pos
  unfold fee
  positivity

lemma algebra (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u) (dp : 0 < d) :
    top p q * top r u * (localFactor d * (radial p * radial r) * ENNReal.ofReal R) =
      ENNReal.ofReal (fee R / (d*q*u)^3) := by
  have := IntervalBackground.unitBallVolumeR3_pos
  have a := cp (show 0 < 2*p by positivity) (show 0 < 2*q by positivity)
  have b := cp (show 0 < 2*r by positivity) (show 0 < 2*u by positivity)
  unfold top mass localFactor radial
  rw [← ENNReal.ofReal_inv_of_pos a,← ENNReal.ofReal_inv_of_pos b]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg _
  unfold content fee
  field_simp
  ring

theorem short (F : FlowData a T) (H : Force T) (m : MeasurableSet K)
    (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) (dp : 0 < d)
    (lo : d ≤ |t-s|) (hi : |t-s| ≤ Local.localTime F.toDensity.M) (v : volume K ≤ ENNReal.ofReal R)
    (pp : 0 < p) (qp : 0 < q) (rp : 0 < r) (up : 0 < u) :
    energy K (orbit F.toDensity H) p q r u (s,t) ≤ ENNReal.ofReal (fee R / (d*q*u)^3) := by
  rw [←algebra pp qp rp up dp]
  have l := region_vol F H m hs ht dp lo hi pp rp
  exact (CycleBox.support pp qp rp up (region_m m (orbit_m F.toDensity H))
    (fun _ a b => ⟨a.1,a.2.2.1,b.2.2.1⟩)).trans
      (mul_le_mul' le_rfl (l.trans (mul_le_mul' le_rfl v)))

end
end CoulombR12.CycleLocal
