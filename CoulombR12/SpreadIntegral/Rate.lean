import CoulombR12.SpreadIntegral.Scale

/-! Comparison cost after integrating the time span, with all fixed coefficients separated from the exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpreadIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open TreeVolume (Config)
open Spread (Layout)
open CycleVisit
set_option linter.unusedSectionVars false
attribute [local irreducible] Returns.Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d J E s t p q u v w H G A M τ : ℝ}
  {F : FlowData a T} {K : Set PhasePoint} {h : Layout D I} {i j : V} {Y : Config I}
  {l : 2 ≤ D.dist i j} {ρ : ℝ → ℝ≥0∞}

def fee (G J H Q : ℝ) := 4*factor J*(6*G*H+Q^2)

theorem rate (nn : 1 ≤ N) (mn : 0 ≤ M) (an : 0 ≤ A) (tn : 0 ≤ τ)
    (dp : 0 < d) (hi : d ≤ 2) (gn : 0 ≤ G) (hp : 0 ≤ H) (jp : 1 ≤ J)
    (floor : N^(-(1/3:ℝ)) ≤ q) (cap : q+tolerance N M τ ≤ Q) :
    amount N G J H A d q (tolerance N M τ)*(d/2)⁻¹ ≤
      fee G J H Q * N^(-1+M+2*A+2*τ) := by
  have f := fp jp
  obtain ⟨u,v⟩ := power nn mn an tn hi
  refine (pieces (zero_lt_one.trans_le nn) dp gn hp jp floor cap A).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left u (by positivity :
      0 ≤ 6*G*H)) (mul_le_mul_of_nonneg_left v (sq_nonneg Q))) (by positivity :
        0 ≤ 2*factor J)).trans_eq ?_
  unfold fee
  ring

theorem rate_nn (nn : 1 ≤ N) (gn : 0 ≤ G) (jp : 1 ≤ J) (hp : 0 ≤ H)
    (dp : 0 < d) (floor : N^(-(1/3:ℝ)) ≤ q) (M τ A : ℝ) :
    0 ≤ amount N G J H A d q (tolerance N M τ) := by
  have np := zero_lt_one.trans_le nn
  have rp := tolerance_pos np M τ
  have qp := (Real.rpow_pos_of_pos np _).trans_le floor
  have z := fp jp
  unfold amount
  positivity

end
end CoulombR12.SpreadIntegral
