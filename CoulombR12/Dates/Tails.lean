import CoulombR12.Dates.Costs

/-! High ordinary and separate marked edges satisfy both the rare-exclusion and the fixed-width bounds. No lower bound for a graph time bin is needed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

open Angles Individual Extraction
variable {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {Tbar A₀ C ℓ R Q v w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

variable (fee : Fees cal M d P.N) (a₁ : Peak cal d e)

include h fee a₁ in
theorem Peak.tails (u : Settings) :
    (physical B u e).real (band e (P.N^d))ᶜ ≤ P.N^(-d)*mass B u e/4 ∧
    (physical B u e).real (band e M)ᶜ ≤ mass B u e/100 := by
  have mp : 0 ≤ margin P.N d := by unfold margin; positivity [P.hN]
  have c := relative u a₁ h.n₃ fee.power mp fee.mul fee.avg
  have s := relative u a₁ h.n₃ fee.fixed mp fee.mul fee.avg
  constructor
  · rw [mul_div_right_comm]
    exact c.trans (mul_le_mul_of_nonneg_right (by unfold margin; linarith only [fee.rare])
      measureReal_nonneg)
  · rw [show mass B u e/100 = (1/100)*mass B u e by ring]
    exact s.trans (mul_le_mul_of_nonneg_right
      (by unfold margin; linarith only [fee.tiny,fee.paid]) measureReal_nonneg)

theorem peak_off (app : cal.Applies e) (hn : 1 ≤ P.N) (pos : 0 < ψ) (tiny : ψ ≤ 1)
    (low : P.N^(-ψ/100) ≤ primary e) (far : secondary e (cell B.T B.L0) ≤ P.N^(-ψ/40))
    (dp : 200*d ≤ ψ) : Peak cal d e := by
  refine ⟨app,(Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans low,far.trans ?_⟩
  have j := mul_le_mul_of_nonneg_left low (Real.rpow_nonneg P.hN.le (-2*d))
  rw [←Real.rpow_add P.hN] at j
  exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans j

theorem peak_separate (app : cal.Applies e) (hn : 1 ≤ P.N)
    (tag : Separate B u ν e) (dp : 0 < d) (l : d ≤ ν) : Peak cal d e := by
  have m : P.N^(4*ν) ≤ primary e := tag.height.le
  refine ⟨app,(Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans m,
    tag.tail.trans ?_⟩
  have j := mul_le_mul_of_nonneg_left m (Real.rpow_nonneg P.hN.le (-2*d))
  rw [←Real.rpow_add P.hN] at j
  exact (Real.rpow_le_rpow_of_exponent_le hn (by linarith)).trans j

end
end CoulombR12.Dates
