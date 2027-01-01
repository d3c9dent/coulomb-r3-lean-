import CoulombR12.CycleSpeed.Two
import CoulombR12.Adjacent.Estimate

/-! Factor the full product of squared speeds. Exchanging the first transition for a third multiplies the squared cost by an exact cubic ratio. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AdjacentDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CycleBox CycleTime CycleSpeed
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k o l w : V}
    {D C d Y u r s h b P : ℝ} {K : Set PhasePoint} {Z : V → Motion}
    {p q J x : V → ℝ} {G : Set (V → ℝ)}

def rest (x : V → ℝ) (o l w : V) :=
  ∏ i ∈ Finset.univ \ {o,l,w}, x i ^ 2

lemma partition (x : V → ℝ) (a : o ≠ l) (b : o ≠ w) (e : l ≠ w) :
    prod x ^ 2 = (x o*x l*x w)^2 * rest x o l w := by
  unfold CycleSpeed.prod rest
  rw [←Finset.prod_sdiff (Finset.subset_univ ({o,l,w} : Finset V)),mul_pow,mul_comm,
    Finset.prod_pow]
  simp [a,b,e,mul_assoc]

lemma main_ratio (p : UnitSpeeds x)
    (a : o ≠ l) (b : o ≠ w) (e : l ≠ w)
    (lo : speed c x i = x l * x o) (hi : speed c x j = x w * x o) :
    ratio c x i j = (Real.sqrt (x l*x w) * rest x o l w / x o)^2 := by
  have s := p.pos o
  have r := p.pos l
  have t := p.pos w
  rw [ratio,lo,hi,show prod x ^ 4 = (prod x ^ 2)^2 by ring,partition x a b e,
    div_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  field_simp

lemma swap_ratio (p : UnitSpeeds x) (c : Circuit V) (i j k : V) :
    ratio c x j k = ratio c x i j * (speed c x i/speed c x k)^3 := by
  have a (v : V) : 0 < speed c x v := mul_pos (p.pos _) (p.pos _)
  have e := a i
  have f := a j
  have g := a k
  unfold ratio
  field_simp

lemma raised (a : 0 < r) : (r^(3/2:ℝ))^2 = r^3 := by
  rw [← Real.rpow_mul_natCast a.le,show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast]

end
end CoulombR12.AdjacentDetails
