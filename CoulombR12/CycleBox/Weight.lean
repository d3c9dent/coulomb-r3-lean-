import CoulombR12.CycleBox.Blur

/-! Cost of replacing every physical test by a product of normalized observations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

def price := 4096 * unitBallVolumeR3 ^ 2
lemma price_pos : 0 < price := by
  have := IntervalBackground.unitBallVolumeR3_pos
  unfold price
  positivity

lemma identity (pp : 0 < p) (qp : 0 < q) :
    ENNReal.ofReal ((p^3*q)⁻¹) = ENNReal.ofReal (price*q^2) * (top p q ^ 2 * mass p q) := by
  have h := IntervalBackground.unitBallVolumeR3_pos
  have b := cp (show 0 < 2*p by positivity) (show 0 < 2*q by positivity)
  have a := price_pos
  rw [top,mass,mass,←ENNReal.ofReal_inv_of_pos b,←ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply congrArg _
  unfold price content
  field_simp
  ring

lemma individual (pp : 0 < p) (qp : 0 < q) (a : x ∈ K) (b : y ∈ K) :
    Spread.atom 1 p q (F x - G y) ≤ ENNReal.ofReal (price*q^2) * blur K F G p q (x,y) := by
  unfold Spread.atom
  rw [one_mul,one_mul]
  by_cases h : F x - G y ∈ box p q
  · rw [indicator_of_mem h,identity pp qp]
    exact mul_le_mul' le_rfl (lower pp qp a b (diff.mpr h))
  rw [indicator_of_notMem h]; exact bot_le

def weight (c : Circuit V) (K : Set PhasePoint) (F : V → V → PhasePoint → PhasePoint)
    (p q : V → ℝ) (z : V → PhasePoint) :=
  (Set.pi univ fun _ : V => K).indicator (fun y =>
    ∏ b, Spread.atom 1 (p b) (q b) (F b b (y b) - F b (c.pred b) (y (c.pred b)))) z

def scale (q : V → ℝ) := ∏ b, ENNReal.ofReal (price*q b^2)

lemma reduce (c : Circuit V) (K : Set PhasePoint) (F : V → V → PhasePoint → PhasePoint)
    {p q : V → ℝ} (pp : ∀ b, 0 < p b) (qp : ∀ b, 0 < q b) (z : V → PhasePoint) :
    weight c K F p q z ≤ scale q *
      tests c volume (fun b => smooth K (F b b) (p b) (q b))
        (fun b => smooth K (F b (c.pred b)) (p b) (q b)) z := by
  unfold weight
  by_cases h : z ∈ Set.pi univ (fun _ : V => K)
  · rw [indicator_of_mem h]
    unfold scale tests
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => individual (pp i) (qp i)
      (h i (mem_univ _)) (h _ (mem_univ _))
  rw [indicator_of_notMem h]; exact bot_le

end
end CoulombR12.CycleBox
