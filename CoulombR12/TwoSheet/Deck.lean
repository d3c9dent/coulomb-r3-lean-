import CoulombR12.TwoFee.Signed
import CoulombR12.TwoSpread.Upper
import CoulombR12.TwoSpread.Lower
import CoulombR12.TwoCover.Theorem

/-! The fixed choices of eq:twoint and the reference measures of eq:bridgealternative. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoSheet
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E H d μ M Q R δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y : V} {e : Sym2 V} {i : I}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}

/-- Each sheet fixes the edge slots and radii before integrating.
The two extra slots are separate labelled dates. -/
structure Deck (B : SimpleGraph V) (I : Type) [Fintype I] (E : ℝ) where
  s : Slots B (I ⊕ Fin 2)
  x : I ⊕ Fin 2 → V
  y : I ⊕ Fin 2 → V
  ends : ∀ j, s.edge j = s(x j,y j)
  b : Scales V E
  raw : I ⊕ Fin 2 → ℝ
  restored : I → Bool

namespace Deck
variable (r : Deck B I E)

def P (j : I ⊕ Fin 2) := r.b.p (r.s.edge j)
def q (j : I ⊕ Fin 2) := r.b.q (r.s.edge j)

def priced (n : ℕ) (μ d : ℝ) :=
  (∀ i, r.P (.inl i) = if r.restored i then r.raw (.inl i) + boxScaleP0 n d
    else r.raw (.inl i)) ∧
  ∀ j, r.P (.inr j) = lifted n μ (r.raw (.inr j))

def ρ (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (i : I) : RoughPin → ℝ≥0∞ :=
  if r.restored i then
    TwoFee.bridge A.Tbar F.base.T E (r.P (.inl i)) (r.q (.inl i))
  else TreeVolume.free n (infR F.base w.β) (spanR F.base w.β) A.Tbar F.base.T A.A

lemma measurable (i : I) : Measurable (r.ρ F w A n i) := by
  unfold ρ
  split
  · exact bridge_m ..
  exact free_meas ..

lemma finite (i : I) (j : RoughPin) : r.ρ F w A n i j ≠ ⊤ := by
  unfold ρ
  split
  · exact TwoFee.bridge_fin _ _ _ _ _ _
  exact free_fin _ _ _ _ _ _ _

lemma scale_le (c : r.priced n μ d) (j : I ⊕ Fin 2) : r.raw j ≤ r.P j := by
  cases j with
  | inl i =>
    rw [c.1 i]
    split
    · exact le_add_of_nonneg_right (by unfold boxScaleP0; positivity)
    exact le_rfl
  | inr i => rw [c.2 i];exact le_max_left ..

lemma at_time (j : I ⊕ Fin 2) :
    r.s.allTimes (clocks p) φ (r.s.edge j) = Sum.elim (clocks p) φ j := by
  cases j
  · exact r.s.at_tree ..
  exact r.s.at_chord ..

end Deck

end
end CoulombR12.TwoSheet
