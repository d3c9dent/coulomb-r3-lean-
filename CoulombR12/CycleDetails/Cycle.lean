import CoulombR12.CycleDetails.Spans

/-! Lemma encounter:cycle in a single statement for the actual occupied sets. One enlargement works at every length, with all quantifiers on tolerances and scales inside the eventual assertion. -/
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

def Estimates (F : FlowData a T) (K : Set PhasePoint) (C d B η A : ℝ)
    (m n : ℕ) : Prop :=
  (∀ (V : Type) [Fintype V] (c : Circuit V), Fintype.card V ≤ m →
    ∀ p q : V → ℝ, Lag.Scales C p q → (∀ i, (n:ℝ)^(-B) ≤ p i) →
      (∀ D : ℝ, 0 < D → D ≤ 1 →
        price F c K C p q (span a T C D p q) ≤
          ENNReal.ofReal (A * (n:ℝ)^η * D^((Fintype.card V:ℤ)-4))) ∧
      (∀ i e g : V, touches c i e → ¬touches c i g →
        ENNReal.ofReal (q e^2) * price F c K C p q (spaced c a T C d p q i) ≤
          ENNReal.ofReal (A * (n:ℝ)^η * Real.sqrt (q g)))) ∧
  ∀ p q r u : ℝ, 0 < p → p ≤ C^2 → 0 < q → 0 < r → (n:ℝ)^(-B) ≤ r → 0 < u →
    (∫⁻ t in separated a T d C p q r u, ∫⁻ z, both F.toDensity K C p q r u t z) ≤
      ENNReal.ofReal (A*(n:ℝ)^η/(q*u))

theorem together (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : returnCondition W F.toDensity) (kp : 0 < κ) (safe : valid F S κ)
    (small : a ≤ Local.localTime F.toDensity.M/4) (dp : 0 < d) (sd : a ≤ d/4)
    (cp : 1 ≤ C) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ B η : ℝ, 0 < B → 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ j : ℕ, j ≤ 2 → Estimates F (Comparison.region F S κ n j) C d B η A m n := by
  obtain ⟨A,b⟩ := uniform C (Comparison.bound F κ) d (max C (2/d)) m
  refine ⟨A,b.pos,?_⟩
  intro B η bp ep
  have up := cp.trans (le_max_left C (2/d))
  filter_upwards [prices F S h kp safe small dp sd cp bp ep,
    prices F S h kp safe small dp sd up bp ep] with n orig aux j hj
  obtain ⟨cap,pair⟩ := orig j hj
  have raised := (aux j hj).1
  constructor
  · intro V inst c len p q s low
    exact ⟨fun _ pos _ => full_span c len b cap s low pos,
      fun _ _ _ ei ng => no_span c len b raised dp s low ei ng⟩
  intro p q r u pp pu qp rp lo up
  apply (pair p q r u pp pu qp rp lo up).trans
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right b.three (by positivity)) (by positivity))

theorem lemma_cycle (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : returnCondition W F.toDensity) :
    ∃ κ : ℝ, 0 < κ ∧ valid F S κ ∧
    (a ≤ Local.localTime F.toDensity.M/4 → ∀ d : ℝ, 0 < d → a ≤ d/4 →
      ∀ C : ℝ, 1 ≤ C → ∀ m : ℕ,
        ∃ A : ℝ, 0 < A ∧ ∀ B η : ℝ, 0 < B → 0 < η → ∀ᶠ n : ℕ in atTop,
          ∀ j : ℕ, j ≤ 2 → Estimates F (Comparison.region F S κ n j) C d B η A m n) := by
  obtain ⟨κ,kp,safe⟩ := layers F S
  exact ⟨κ,kp,safe,fun sm _ dp sd _ cp m => together F S h kp safe sm dp sd cp m⟩

end
end CoulombR12.CycleDetails
