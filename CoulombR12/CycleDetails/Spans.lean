import CoulombR12.CycleDetails.Constant

/-! Whole-span power and the distinguished gap estimate with no other span constraint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CycleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section2.Background
open Returns OccupiedCycle
open CycleIntegral (orbits)
open CycleSpeed (touches)
open Lag (Circuit)
variable {V : Type} [Fintype V] {c : Circuit V} {i j e g : V}
    {a T B C D R M d η A U κ : ℝ} {K : Set PhasePoint} {F : FlowData a T}
    {p q t : V → ℝ} {W : Weights} {n m : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Force.go Density.move
set_option linter.unusedSectionVars false

def price (F : FlowData a T) (c : Circuit V) (K : Set PhasePoint) (C : ℝ)
    (p q : V → ℝ) (G : Set (V → ℝ)) :=
  OccupiedCycle.integral c K (orbits F (fun _ => 0)) C p q G

theorem full_span (c : Circuit V) (len : Fintype.card V ≤ m)
    (h : Uniform C R d U A m) (b : Budget F C R B η K n)
    (s : Lag.Scales C p q) (low : ∀ i, (n:ℝ)^(-B) ≤ p i) (dp : 0 < D) :
    price F c K C p q (span a T C D p q) ≤
      ENNReal.ofReal (A * (n:ℝ)^η * D^((Fintype.card V:ℤ)-4)) := by
  have test : Tests a T C D B n p q (span a T C D p q) :=
    ⟨⟨s,dp,span_meas ..,fun _ ht i => (ht.1 i).1,fun _ ht => ht.2.1⟩,low,
      fun _ ht i => (ht.1 i).2⟩
  apply (cycle c b test (fun _ ht => ht.2.2)).trans
  rw [OccupiedCycle.form]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.one _ len) (by positivity)) (by positivity))

theorem no_span (c : Circuit V) (len : Fintype.card V ≤ m)
    (h : Uniform C R d (max C (2/d)) A m)
    (b : Budget F (max C (2/d)) R B η K n) (dp : 0 < d)
    (s : Lag.Scales C p q) (low : ∀ i, (n:ℝ)^(-B) ≤ p i)
    (ei : touches c i e) (ng : ¬touches c i g) :
    ENNReal.ofReal (q e^2) * price F c K C p q (spaced c a T C d p q i) ≤
      ENNReal.ofReal (A * (n:ℝ)^η * Real.sqrt (q g)) := by
  have t := broad F c dp s low i
  apply (mul_le_mul' le_rfl (monotone c K (orbits F (fun _ => 0)) (le_max_left C (2/d))
    s (spaced c a T C d p q i))).trans
  apply (prescribed c b t ei ng (fun _ ht => ht.2)).trans
  rw [rewrite_bonus]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.two _ len) (by positivity)) (by positivity))

end
end CoulombR12.CycleDetails
