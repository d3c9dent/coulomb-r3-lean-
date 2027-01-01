import CoulombR12.CycleDetails.Dates

/-! Only the auxiliary upper constant changes. The original full set of allowed times and the original test radii remain on the left. -/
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

theorem atom_mono (h : C ≤ U) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (z : PhasePoint) :
    Spread.atom C p q z ≤ Spread.atom U p q z := by
  unfold Spread.atom
  by_cases x : z ∈ Lag.box (C*p) (C*q)
  · obtain ⟨a,b⟩ := Lag.box_mem.mp x
    have y : z ∈ Lag.box (U*p) (U*q) :=
      Lag.box_mem.mpr ⟨a.trans (mul_le_mul_of_nonneg_right h hp.le),
        b.trans (mul_le_mul_of_nonneg_right h hq.le)⟩
    rw [indicator_of_mem x,indicator_of_mem y]
  rw [indicator_of_notMem x];exact bot_le

theorem monotone (c : Circuit V) (K : Set PhasePoint) (Z : V → CycleBox.Motion)
    (h : C ≤ U) (s : Lag.Scales C p q) (G : Set (V → ℝ)) :
    OccupiedCycle.integral c K Z C p q G ≤ OccupiedCycle.integral c K Z U p q G := by
  refine lintegral_mono fun t => lintegral_mono fun z => ?_
  unfold product
  by_cases x : z ∈ Set.pi univ (fun _ : V => K)
  · rw [indicator_of_mem x,indicator_of_mem x]
    exact Finset.prod_le_prod fun i _ => atom_mono h (s.pos i) (s.vel i) _
  rw [indicator_of_notMem x];exact bot_le

theorem raise (s : Lag.Scales C p q) (h : C ≤ U) : Lag.Scales U p q :=
  ⟨s.one.trans h,s.pos,s.vel,fun i =>
    (s.le i).trans (mul_le_mul_of_nonneg_right h (s.vel i).le),fun i => (s.cap i).trans h⟩

theorem broad (F : FlowData a T) (c : Circuit V) (dp : 0 < d)
    (s : Lag.Scales C p q) (low : ∀ i, (n:ℝ)^(-B) ≤ p i) (i : V) :
    Tests a T (max C (2/d)) d B n p q (spaced c a T C d p q i) := by
  have g : C ≤ max C (2/d) := le_max_left ..
  exact OccupiedCycle.global F dp ((div_le_iff₀ dp).mp (le_max_right ..))
    (spaced_meas ..) (raise s g) (fun _ ht j => (ht.1 j).1) low fun _ ht j e =>
      ((ht.1 j).2 e).trans (mul_le_mul_of_nonneg_right g (s.pos j).le)

end
end CoulombR12.CycleDetails
