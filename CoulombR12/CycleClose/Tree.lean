import CoulombR12.CycleClose.Circuit

/-! The close-date gain survives the elimination of branches and integration over all pin bins. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleClose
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
open CycleCompact (near near_m)
open CycleIntegral (count)
variable {s : ℝ}

open CycleDensity (Allows BinFits maxScale)
open CycleRate (walk scales total)
variable {ρ : I → RoughPin → ℝ≥0∞}

theorem per_bin (h : Layout D I) (u v : V) (l : 2 ≤ D.dist u v) (a₁ : Input F C δ R Q η K n)
    (ct : Fintype.card V ≤ k) (m : maxScale S r ≤ Q) (j : Fits n Q b d)
    (card : 4 ≤ Fintype.card (roundTrip h.tree u v l).rim) (ps : 0 < s) (ss : s ≤ 1)
    {z : I → Spread.PairBin (n:ℝ)} (f : ∀ i, BinFits n r S (z i)) :
    let c := roundTrip h.tree u v l
    gross h F (fun _ => 0) u v K (range c u F C δ b d s) b d r S z ≤
      bound a T C R Q k * ENNReal.ofReal ((n:ℝ)^η / δ) * ENNReal.ofReal (count c.rim^2*s) := by
  let c := roundTrip h.tree u v l
  have g := scales h u v m j f
  let p := skim c.rim (h.extend u v (pos S z) b)
  let q := skim c.rim (h.extend u v (vel S z) d)
  refine (single h F (fun _ => 0) u v l a₁.m range_m z
    (fun i => (g i).pos) (fun i => (g i).vel) (fun i => (g i).cap)
    (G:=sectionTimes F C δ s p q) section_m ?_).trans ?_
  · intro t m y
    have e := walk h u v c m.1 y
    exact ⟨e.1,e.2,m.2⟩
  refine (mul_le_mul' (core a₁ c.circ (p:=p) (q:=q) (fun i => g i) card ps ss) le_rfl).trans ?_
  rw [mul_right_comm _ (ENNReal.ofReal (count c.rim^2*s))]
  exact mul_le_mul' (uniform c ct _) le_rfl

def witness (h : Layout D I) (F : FlowData a T) (u v : V) (l : 2 ≤ D.dist u v)
    (K : Set PhasePoint) (C δ b d s : ℝ) :=
  test h F (fun _ => 0) u v K (range (roundTrip h.tree u v l) u F C δ b d s) b d

lemma witness_m (h : Layout D I) (F : FlowData a T) (l : 2 ≤ D.dist u v)
    (m : MeasurableSet K) : Measurable (witness h F u v l K C δ b d s) :=
  test_m _ _ _ _ _ _ _ _ _ m range_m

theorem tree (h : Layout D I) (u v : V) (l : 2 ≤ D.dist u v)
    (a₁ : Input F C δ R Q η K n) (ct : Fintype.card V ≤ k)
    (m : maxScale S r ≤ Q) (j : Fits n Q b d)
    (hn : 1 ≤ (n:ℝ)) (r₀ : 1 ≤ r) (l₀ : 0 ≤ L) (cp : 2*(r+4) ≤ S)
    (me : ∀ i, Measurable (ρ i)) (fin : ∀ i y, ρ i y ≠ ⊤)
    (f : ∀ i, CycleDensity.Fits n r T a L (ρ i))
    (card : 4 ≤ Fintype.card (roundTrip h.tree u v l).rim) (ps : 0 < s) (ss : s ≤ 1) :
    integrate (pinLaw ρ) (witness h F u v l K C δ b d s) ≤
      total a T C R Q n S L η k * ENNReal.ofReal δ⁻¹ *
      ENNReal.ofReal (count (roundTrip h.tree u v l).rim^2*s) := by
  refine (tested h F (fun _ => 0) u v a₁.m range_m hn r₀ l₀ cp ct me fin f
    (fun _ y => per_bin h u v l a₁ ct m j card ps ss y)).trans_eq ?_
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (zero_le_one.trans a₁.nn),CycleRate.total]
  simp only [mul_assoc]

end
end CoulombR12.CycleClose
