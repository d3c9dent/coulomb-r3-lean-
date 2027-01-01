import CoulombR12.Fork.Integrated
import CoulombR12.Fan.Band

/-! From occupation to a hit anywhere on the closed interval, with both time endpoints included. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

variable {e : Launch × Launch} {U : Set (Launch × Launch)}

theorem survival (f : Parent T D X) (h : Parent T D Y)
    (pp : 0 < p) (pt : p ≤ T) (rn : 0 ≤ R) (r : ℝ) (x y : R3) (P : Density T) :
    ENNReal.ofReal p * volume (hit P X Y x y R p r) ≤
    volume (meeting P X Y x y R (widen P D R*p) r) := by
  have i := (hit_closed P f.cont h.cont x y R p r).measurableSet
  rw [← setLIntegral_const,← lintegral_indicator i]
  conv_rhs => rw [Measure.volume_eq_prod]
  rw [
    Measure.prod_apply (meeting_closed P f.cont h.cont _ _ _ _ _).measurableSet]
  apply lintegral_mono
  intro z
  by_cases v : z ∈ hit P X Y x y R p r
  · rw [indicator_of_mem v]
    obtain ⟨t,b⟩ := v
    obtain ⟨I,s,c,a⟩ := Fan.interval b.2.1 pp pt
    refine (ENNReal.ofReal_le_ofReal c).trans ?_
    rw [ofReal_measureReal s]
    exact measure_mono fun u g => keep f h rn b (a u g).1 (a u g).2
  rw [indicator_of_notMem v]
  exact bot_le

def total (P : Density T) (C D R p r δ : ℝ) :=
  sumCost P C D R (widen P D R*p) r δ * T / p

lemma sum_nn (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (dn : 0 ≤ D) (rn : 0 ≤ R)
    (pn : 0 ≤ p) (sn : 0 ≤ δ) (r : ℝ) : 0 ≤ sumCost P C D R p r δ := by
  have i := price_nn (remainder_nn P tn) rn
  have j := density_nn P dn rn tn
  have k := size_nn rn
  unfold sumCost
  positivity

theorem cost (g : BadLength P C) (cn : 0 ≤ C) (f : Parent T D X) (h : Parent T D Y)
    (pp : 0 < p) (pt : p ≤ T) (rp : 0 < r) (ru : r ≤ 1) (rn : 0 ≤ R)
    (dp : 0 < δ) (du : δ ≤ 1) (x y : R3) :
    volume (hit P X Y x y R p r) ≤ ENNReal.ofReal (total P C D R p r δ) := by
  have tn := pp.le.trans pt
  have w := mul_pos (widen_pos P tn f.nn rn) pp
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr pp).ne' ENNReal.ofReal_ne_top]
  refine ((survival f h pp pt rn r x y P).trans
    (integral_bound g cn f h w rp ru rn dp du x y)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sum_nn P tn cn f.nn rn w.le dp.le r),← ENNReal.ofReal_mul pp.le]
  congr 1
  unfold total
  field_simp

end
end CoulombR12.Fork
