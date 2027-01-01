import CoulombR12.CycleForced.Power

/-! Bound the tree integral using only a radius floor and a single exceptional motion on the circuit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleForced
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
open CycleRate (Input Fits window window_m zone zone_m short coin fee_upper coin_upper bound uniform)
variable {B L₀ Z : ℝ} {E : I → Set RoughPin} {e : V}
open CycleIntegral (orbits)
open CycleDensity (maxScale BinFits)
open CycleFloor (valid valid_m openBin)

variable {ρ : I → RoughPin → ℝ≥0∞}

theorem per_bin (h : Layout D I) (u v : V) (l : 2 ≤ D.dist u v) (a₁ : Input F C δ R Q η K n)
    (ct : Fintype.card V ≤ k) (m : maxScale S r ≤ Q) (j : Fits n Q b d) (lb : B ≤ b)
    (lim : Limit (fun i : (roundTrip h.tree u v l).rim => H i) B L₀ Z)
    {z : I → Spread.PairBin (n:ℝ)} (f : openBin r S B z) :
    let c := roundTrip h.tree u v l
    gross h F H u v K (CycleRate.window c u F C δ b d) b d r S z ≤
      bound a T C R Q k * ENNReal.ofReal ((n:ℝ)^η / δ) * ENNReal.ofReal Z := by
  let c := roundTrip h.tree u v l
  have g := CycleRate.scales h u v m j (z:=z) (fun i => (f i).1)
  let p := skim c.rim (h.extend u v (pos S z) b)
  let q := skim c.rim (h.extend u v (vel S z) d)
  have bn (i : c.rim) : B ≤ p i := by
    unfold p skim Layout.extend
    split
    · exact (f _).2
    exact lb
  refine (single h F H u v l a₁.m CycleRate.window_m z
    (fun i => (g i).pos) (fun i => (g i).vel) (fun i => (g i).cap)
    zone_m (fun _ t w => CycleRate.walk h u v c t w)).trans ?_
  refine (mul_le_mul' (core a₁ c.circ (p:=p) (q:=q) (fun i => g i) bn lim) le_rfl).trans ?_
  rw [mul_right_comm _ (ENNReal.ofReal Z)]
  exact mul_le_mul' (uniform c ct _) le_rfl

def witness (h : Layout D I) (F : FlowData a T) (H : V → Force T) (u v : V)
    (l : 2 ≤ D.dist u v) (K : Set PhasePoint) (C δ b d : ℝ) :=
  test h F H u v K (CycleRate.window (roundTrip h.tree u v l) u F C δ b d) b d

lemma witness_m (h : Layout D I) (F : FlowData a T) (H : V → Force T) (l : 2 ≤ D.dist u v)
    (m : MeasurableSet K) : Measurable (witness h F H u v l K C δ b d) :=
  test_m _ _ _ _ _ _ _ _ _ m CycleRate.window_m

theorem tree (h : Layout D I) (u v : V) (l : 2 ≤ D.dist u v)
    (a₁ : Input F C δ R Q η K n) (ct : Fintype.card V ≤ k)
    (m : maxScale S r ≤ Q) (j : Fits n Q b d)
    (hn : 1 ≤ (n:ℝ)) (r₀ : 1 ≤ r) (l₁ : 0 ≤ L) (cp : 2*(r+4) ≤ S)
    (me : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤) (e : ∀ i, MeasurableSet (E i))
    (f : ∀ i, CycleFloor.Fits n r T a L B (E i) (ρ i)) (lb : B ≤ b)
    (lim : Limit (fun i : (roundTrip h.tree u v l).rim => H i) B L₀ Z) :
    integrate (pinLaw ρ) ((valid E).indicator (witness h F H u v l K C δ b d)) ≤
      CycleRate.total a T C R Q n S L η k * ENNReal.ofReal δ⁻¹ * ENNReal.ofReal Z := by
  refine (CycleFloor.tested h F H u v a₁.m CycleRate.window_m hn r₀ l₁ cp ct me fin e f
    (fun _ y => per_bin h u v l a₁ ct m j lb lim y)).trans_eq ?_
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (zero_le_one.trans a₁.nn),CycleRate.total]
  simp only [mul_assoc]

end
end CoulombR12.CycleForced
