import CoulombR12.CycleRate.Pin

/-! The unforced signed-time ring test directly on the original product of retained pin laws. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleMotion CycleTrim
open Spread (Loop atom atom_m skim skim_m roundTrip Layout liftOut)
open CycleIntegral (amount mult cut inflate toll localFee)
open CycleLong (trueTime)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a T C Q N R r η L δ x y b d U S : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ p q : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {K : Set PhasePoint} {c : Loop V} {n k : ℕ}

variable {ρ : I → RoughPin → ℝ≥0∞}

def total (a T C R Q N S L η : ℝ) (k : ℕ) :=
  Layout.penalty N (max 1 (CycleDensity.weight S L)) k * bound a T C R Q k *
    ENNReal.ofReal (N^η)

def witness (h : Layout D I) (F : FlowData a T) (u v : V) (l : 2 ≤ D.dist u v)
    (K : Set PhasePoint) (C δ b d : ℝ) :=
  test h F (fun _ => 0) u v K (window (roundTrip h.tree u v l) u F C δ b d) b d

lemma witness_m (h : Layout D I) (F : FlowData a T) (l : 2 ≤ D.dist u v)
    (m : MeasurableSet K) : Measurable (witness h F u v l K C δ b d) :=
  test_m _ _ _ _ _ _ _ _ _ m window_m

theorem tree (h : Layout D I) (u v : V) (l : 2 ≤ D.dist u v)
    (a₁ : Input F C δ R Q η K n) (ct : Fintype.card V ≤ k)
    (m : CycleDensity.maxScale S r ≤ Q) (j : Fits n Q b d)
    (hn : 1 ≤ (n:ℝ)) (r₀ : 1 ≤ r) (l₀ : 0 ≤ L) (cp : 2*(r+4) ≤ S)
    (me : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (f : ∀ i, CycleDensity.Fits n r T a L (ρ i)) :
    integrate (pinLaw ρ) (witness h F u v l K C δ b d) ≤
      total a T C R Q n S L η k * ENNReal.ofReal δ⁻¹ := by
  refine (tested h F (fun _ => 0) u v a₁.m window_m hn r₀ l₀ cp ct me fin f
    (fun _ y => per_bin h u v l a₁ ct m j y)).trans_eq ?_
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (zero_le_one.trans a₁.nn),total]
  simp only [mul_assoc]

end
end CoulombR12.CycleRate
