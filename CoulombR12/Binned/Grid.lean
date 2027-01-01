import CoulombR12.Binned.Seed
import CoulombR3.Section3.SpeedGrid

/-! A finite logarithmic grid, capped at the trivial volume regime. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (countM)

def Small (J : Full n) (g : Sym2 (Fin n) → ℝ) (M : ℝ) :=
  ∀ j ∈ J.edgeSet, g j ≤ (n:ℝ)^M

theorem grid {D : Full n} {θ : ℝ} {f : Sym2 (Fin n) → ℝ} (hp : 0 < θ) (one : 1 < (n:ℝ))
    (low : ∃ e ∈ D.edgeSet, (n:ℝ)^(3/10:ℝ) ≤ f e) :
    ∃ i : Fin (countM θ), 3/10 ≤ VelocityTest.level i ∧
      (Small D f (VelocityTest.level i) ∨ 1 ≤ VelocityTest.level i) ∧
      ∃ e ∈ D.edgeSet, (n:ℝ)^(VelocityTest.level i-θ) ≤ f e := by
  let g : ℕ → Prop := fun j => Small D f (θ*j) ∨ 1 ≤ θ*j
  have e : ∃ j, g j := ⟨⌈1/θ⌉₊,.inr ((div_le_iff₀' hp).mp (Nat.le_ceil _))⟩
  have u : Nat.find e ≤ ⌈1/θ⌉₊ := Nat.find_min' e
    (.inr ((div_le_iff₀' hp).mp (Nat.le_ceil _)))
  let i : Fin (countM θ) := ⟨Nat.find e,Nat.lt_succ_of_le u⟩
  have a : Small D f (VelocityTest.level i) ∨ 1 ≤ VelocityTest.level i := Nat.find_spec e
  have d : 3/10 ≤ VelocityTest.level i := by
    obtain ⟨e,m,h⟩ := low
    rcases a with c|c
    · exact le_of_not_gt fun v => (Real.rpow_lt_rpow_of_exponent_lt one v).not_ge (h.trans (c e m))
    linarith
  have z : 0 < Nat.find e := Nat.pos_of_ne_zero fun h => by
    simp only [VelocityTest.level,i,h,Nat.cast_zero,mul_zero] at d
    linarith
  have b : ¬Small D f (θ*(↑(Nat.find e - 1) : ℝ)) :=
    fun p => Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega) (.inl p)
  change ¬ ∀ j ∈ D.edgeSet, f j ≤ (n:ℝ)^(θ*(↑(Nat.find e-1) : ℝ)) at b
  push Not at b
  obtain ⟨j,m,t⟩ := b
  refine ⟨i,d,a,j,m,?_⟩
  have eq : VelocityTest.level i-θ = θ*(↑(Nat.find e - 1) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ Nat.find e from z),Nat.cast_one,mul_sub,mul_one]
    rfl
  rw [eq]
  exact t.le


end
end CoulombR12.Binned
