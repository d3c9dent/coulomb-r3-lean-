import CoulombR12.IsolatedDate.Trim

/-! Dropping the star test yields a bound proportional to the isolated speed squared. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

open CycleFunds (volumeCap volume_bound)

def massFee (M R : ℝ) := 4*volumeCap R*ShortPath.mass M

lemma mass_nonneg (M R : ℝ) : 0 ≤ massFee M R := by
  have v := (volume_bound R).1
  unfold massFee ShortPath.mass
  positivity

lemma mass (F : FlowData a T) (mk : MeasurableSet K) (sub : K ⊆ closedBall (0:PhasePoint) R)
    (mp : 1 ≤ M) (rp : 0 < r) (qp : 0 < Q) (lp : 0 < L) (hn : 0 ≤ H) (d q A : ℝ) :
    (∫⁻ w, ticket F K M d r Q L q A H w) ≤
      ENNReal.ofReal (massFee M R * H * (Q^2/L^3)) := by
  have m := zero_lt_one.trans_le mp
  have u := (volume_bound R).1
  have i := (measure_mono sub).trans (volume_bound R).2
  have j : MeasurableSet (CycleLong.dates a T) := measurableSet_Icc.prod measurableSet_Icc
  rw [trim F mk j (fun _ h => h.1)]
  refine (lintegral_mono (μ:=volume.restrict (CycleLong.dates a T))
    (fun e => mass_slice F mk e M d r Q L q A H)).trans ?_
  rw [setLIntegral_const]
  refine (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' le_rfl i)) (area F)).trans_eq ?_
  rw [box_eq (by positivity) (by positivity)]
  have h : 0 ≤ content (M*r) (M*Q) := by unfold content;positivity
  rw [←ENNReal.ofReal_mul h,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold massFee ShortPath.mass content
  field_simp

end
end CoulombR12.IsolatedDate
