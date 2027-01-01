import CoulombR12.TwoSheet.Witness

/-! One physical prefix pays the ordinary and restored pins as well as both normalized chord times. -/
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

variable {r : Deck B I (gate F w H)}
    {g : (I ⊕ Fin 2) → LocalEdge h.P}
variable (v : Witness h r d u L p φ g) (k₀ : Available F w A n) (hp : 0 ≤ H)

lemma Deck.hit (r : Deck B I E) (j : I ⊕ Fin 2)
    (m : Test E (r.P j) (r.q j) (L (r.x j) t - L (r.y j) t)) :
    r.b.test L (r.s.edge j) t = TwoFee.unit (r.P j) (r.q j) := by
  unfold Deck.P Deck.q at m ⊢
  rw [r.ends j] at m ⊢
  exact ite_eq_left m

namespace Witness
include v k₀ hp

lemma tree (i : I) (nz : r.ρ F w A n i (p i) ≠ 0) :
    Test (TwoFee.gate F w H) (r.P (.inl i)) (r.q (.inl i)) (p i).2 ∧
    r.ρ F w A n i (p i) ≤ toll F w A n * TwoFee.unit (r.P (.inl i)) (r.q (.inl i)) := by
  unfold Deck.ρ at nz ⊢
  cases c : r.restored i with
  | false =>
    rw [c,ite_eq_right Bool.false_ne_true] at nz
    rw [ite_eq_right Bool.false_ne_true,v.priced.1 i,c,ite_eq_right Bool.false_ne_true]
    exact ordinary_signed k₀.sample (v.reading (.inl i)).bin
      (by unfold TwoFee.gate;linarith) (v.plain i c) nz
  | true =>
    rw [c,ite_eq_left rfl] at nz
    rw [ite_eq_left rfl]
    obtain ⟨b,m⟩ := TwoFee.bridge_used (t:=(p i).1) (y:=(p i).2) nz
    exact ⟨b,m.le.trans (le_mul_of_one_le_left' (TwoFee.fee_one k₀.sample))⟩

lemma tree_cost (i : I) :
    r.ρ F w A n i (p i) ≤ toll F w A n *
      r.b.test L (r.s.edge (.inl i)) (clocks p i) := by
  by_cases e : r.ρ F w A n i (p i) = 0
  · rw [e];exact bot_le
  obtain ⟨f,b⟩ := v.tree k₀ hp i e
  rw [r.hit (.inl i) (L:=L) (t:=clocks p i) (f.sign (v.moved i).symm)]
  exact b

lemma chord_cost (j : Fin 2) :
    TwoFee.pulse F.base A (g (.inr j)) (φ j) ≤ TwoFee.charge n μ w.α * toll F w A n *
      r.b.test L (r.s.edge (.inr j)) (φ j) := by
  by_cases e : TwoFee.pulse F.base A (g (.inr j)) (φ j) = 0
  · rw [e];exact bot_le
  obtain ⟨f,b⟩ := (v.reading (.inr j)).chord_pair k₀ hp (v.floor j) e
    (v.names _) (v.paths _) (v.paths _)
  rw [←v.priced.2 j] at f b
  rw [r.hit (.inr j) (L:=L) (t:=φ j) f]
  exact b

end Witness

end
end CoulombR12.TwoSheet
