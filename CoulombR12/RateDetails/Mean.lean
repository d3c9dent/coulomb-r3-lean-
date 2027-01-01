import CoulombR12.RateDetails.Residual

/-! Sum the per-label bounds on unordered pairs before invoking the two ranks. The analytic upper bound is little-o of the requested power. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Sync CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section3.FirstEquality
open CoulombR12.Rates CoulombR12.Strong
open Passages.Graph
open CoulombR3.Section4.Rates (Pair edgeConst singleton_mass twice_pairs)
variable {n k : ℕ} {D Z ε η γ d c C τ : ℝ} {B : IntervalBackground} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}
set_option linter.unusedSectionVars false

def bound (B : IntervalBackground) (r : Coordinates.Range) (u : Settings) (N W : ℝ) :=
  sqCost B * (N^(-1+4*r.γ) + 2*traceFee r B u.A * (Real.log N / N^2) * W)

def endRate (B : IntervalBackground) (r : Coordinates.Range) (u : Settings) (D N : ℝ) :=
  sqCost B * (N^(-1+4*r.γ) + traceFee r B u.A * edgeConst D * Real.log N * N^(-1+r.δ))

theorem mean (np : 0 < (n:ℝ)) (v : Rows r B u.A C y P) :
    (1/(n:ℝ))*∑ i, error B y i ^ 2 ≤ bound B r u n (pairs P B u) := by
  have i := Finset.sum_le_sum (s:=Finset.univ) fun i _ => v.sq i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,row_sum,rate_square np] at i
  refine (mul_le_mul_of_nonneg_left i (show 0 ≤ 1/(n:ℝ) by positivity)).trans_eq ?_
  unfold bound
  field_simp

theorem bounded (dp : 0 < D) (h : IsOrbit B y B.T P)
    (b : Passages.Marks.Before B.toVlasovBackground P u.Tbar u.A u.ψ u.ε Λ)
    (pr : controlled r B.toVlasovBackground u D Z hn (labels hn hc) P.t₁) :
    bound B r u n (pairs P B u) ≤ endRate B r u D n := by
  have old : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np := zero_lt_one.trans_le old
  have lg := Real.log_nonneg old
  have nn : 0 ≤ sqCost B := by unfold sqCost; positivity
  have m := trace_nn u.ap r B
  have ⟨g,k,l⟩ := weights dp h b pr
  unfold bound endRate
  apply mul_le_mul_of_nonneg_left _ nn
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (g.trans (k.trans l)) (by positivity :
    0 ≤ 2*traceFee r B u.A * (Real.log n / (n:ℝ)^2))).trans_eq ?_
  rw [show (n:ℝ)^(1+r.δ) = (n:ℝ)^2 * (n:ℝ)^(-1+r.δ) by
    rw [← Real.rpow_natCast (n:ℝ) 2,← Real.rpow_add np]
    congr 1
    push_cast
    ring]
  unfold edgeConst
  field_simp
  ring

theorem vanish (r : Coordinates.Range) (B : IntervalBackground)
    (u : Settings) (D : ℝ) (hd : r.δ < ε) (hg : 4*r.γ < ε) :
    Tendsto (fun N : ℝ => endRate B r u D N / N^(-1+ε)) atTop (𝓝 0) := by
  have z := tendsto_rpow_neg_atTop (sub_pos.mpr hg)
  have l := (isLittleO_log_rpow_atTop (sub_pos.mpr hd)).tendsto_div_nhds_zero
  have w := (z.add (l.const_mul (traceFee r B u.A * edgeConst D))).const_mul (sqCost B)
  rw [mul_zero,add_zero,mul_zero] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N np
  change sqCost B*(N^(-(ε-4*r.γ)) + traceFee r B u.A * edgeConst D *
    (Real.log N / N^(ε-r.δ))) = _
  have a : N^(-(ε-4*r.γ)) = N^(-1+4*r.γ)/N^(-1+ε) := by
    rw [← Real.rpow_sub np]
    congr 1
    ring
  have b : N^(ε-r.δ) = N^(-1+ε)/N^(-1+r.δ) := by
    rw [← Real.rpow_sub np]
    congr 1
    ring
  rw [a,b,endRate]
  field_simp

theorem little (r : Coordinates.Range) (B : IntervalBackground)
    (u : Settings) (D : ℝ) (hd : r.δ < ε) (hg : 4*r.γ < ε) :
    (endRate B r u D) =o[atTop] (fun N : ℝ => N^(-1+ε)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (vanish r B u D hd hg)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N np
    exact fun h => ((Real.rpow_pos_of_pos np (-1+ε)).ne' h).elim

end
end CoulombR12.RateDetails
