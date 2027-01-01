import CoulombR12.TwoSheet.Prices

/-! The exact prefactor, before multiplication by the inverse weights. -/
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

def both (F : FlowData a σ) (A : Graph.Settings) {U : GroupSystem n}
    (l : Fin 2 → LocalEdge U) (φ : Fin 2 → ℝ) :=
  ∏ j, TwoFee.pulse F.base A (l j) (φ j)

def cost (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (n m : ℕ) (μ : ℝ) :=
  (toll F w A n)^(m+2) * ENNReal.ofReal ((n:ℝ)^(-2+24*μ+8*w.α))

lemma cost_fin : cost F w A n k μ ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_ne_top (TwoFee.fee_fin _ _ _ _ _)) ENNReal.ofReal_ne_top

namespace Deck
lemma factors (r : Deck B I E) :
    r.b.product B L (r.s.allTimes (clocks p) φ) =
      (∏ i, r.b.test L (r.s.edge (.inl i)) (clocks p i)) *
      ∏ j, r.b.test L (r.s.edge (.inr j)) (φ j) := by
  rw [Scales.product,r.s.product,Fintype.prod_sum_type]
  simp only [Slots.at_tree,Slots.at_chord]

lemma deposit_fin (r : Deck B I E) : deposit (r.ρ F w A n) p ≠ ⊤ :=
  ENNReal.prod_ne_top fun i _ => r.finite i _

end Deck

namespace Witness
include v k₀ hp
theorem total :
    deposit (r.ρ F w A n) p * both F A (fun j => g (.inr j)) φ ≤
    cost F w A n (Fintype.card I) μ * r.b.product B L (r.s.allTimes (clocks p) φ) := by
  rw [r.factors]
  have a₀ := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => v.tree_cost k₀ hp i)
  have a₁ := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => v.chord_cost k₀ hp j)
  refine (mul_le_mul' a₀ a₁).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_const,Finset.card_univ,Finset.card_univ,Fintype.card_fin,
    mul_pow,TwoFee.square k₀.sample.pn,cost,pow_add]
  ac_rfl
end Witness

end
end CoulombR12.TwoSheet
