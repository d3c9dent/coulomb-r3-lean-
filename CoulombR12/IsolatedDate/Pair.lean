import CoulombR12.IsolatedDate.Trim

/-! Using both visits. The speed from renormalizing the second box cancels its inverse in the separated estimate. -/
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

open OccupiedCycle (separated both)

def pairFee (M : ℝ) := M^12 * CycleBox.price^2

lemma pair_nonneg (M : ℝ) : 0 ≤ pairFee M := by unfold pairFee;positivity

def PairPrice (F : FlowData a T) (K : Set PhasePoint) (M d b E : ℝ) :=
  ∀ r Q L q : ℝ, 0 < r → r ≤ M^2 → 0 < Q → 0 < L → b ≤ L → 0 < q →
    (∫⁻ e in separated a T d M r Q L q, ∫⁻ z, both F.toDensity K M r Q L q e z) ≤
      ENNReal.ofReal (pairFee M * E/(Q*q))

lemma point (F : FlowData a T) (rp : 0 < r) (qp : 0 < Q) (lp : 0 < L)
    (up : 0 < q) (an : 0 ≤ A) (hn : 0 ≤ H) (K : Set PhasePoint)
    (M d : ℝ) (e : Dates) (z : Twin) :
    ticket F K M d r Q L q A H (e,z) ≤
      ENNReal.ofReal (H/L^3*((L+A)^3*(q+A))) *
        both F.toDensity K M r Q (L+A) (q+A) e z := by
  by_cases k : (e,z) ∈ hits F K M d r Q L q A
  · have hk := k
    obtain ⟨_,hz,hr,hl⟩ := hk
    dsimp only [launch,coast] at hr hl
    dsimp only at hz
    dsimp only [both]
    rw [ticket,indicator_of_mem k,indicator_of_mem hz,atom,indicator_of_mem hr,atom,
      indicator_of_mem hl,←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    have l : 0 < L+A := by positivity
    have u : 0 < q+A := by positivity
    field_simp
  rw [ticket,indicator_of_notMem k]
  exact bot_le

lemma pair (F : FlowData a T) (mk : MeasurableSet K) (pay : PairPrice F K M d b E)
    (rp : 0 < r) (cap : r ≤ M^2) (qp : 0 < Q) (lp : 0 < L) (bl : b ≤ L)
    (up : 0 < q) (an : 0 ≤ A) (hn : 0 ≤ H) :
    (∫⁻ w, ticket F K M d r Q L q A H w) ≤
      ENNReal.ofReal (pairFee M * E * H * ((L+A)^3/(Q*L^3))) := by
  have l : 0 < L+A := by positivity
  have u : 0 < q+A := by positivity
  have k := pay r Q (L+A) (q+A) rp cap qp l (bl.trans (le_add_of_nonneg_right an)) u
  have m : MeasurableSet (separated a T d M r Q (L+A) (q+A)) :=
    sep_m measurable_id measurable_const
  rw [trim F mk m (Subset.refl _)]
  refine le_trans (b:= ENNReal.ofReal (H/L^3*((L+A)^3*(q+A))) * _)
    ?_ ((mul_le_mul' le_rfl k).trans_eq ?_)
  · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun e => ?_
    dsimp only
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (point F rp qp lp up an hn K M d e)
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end
end CoulombR12.IsolatedDate
