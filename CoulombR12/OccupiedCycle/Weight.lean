import CoulombR12.OccupiedCycle.Powers

/-! The paper's normalized test, with a common constant in both balls and in the negative-time restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

def posScale (C : ℝ) (p : V → ℝ) := fun i => C^2*p i
def velScale (C : ℝ) (q : V → ℝ) := fun i => C*q i

def product (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (C : ℝ)
    (p q t : V → ℝ) (z : V → PhasePoint) :=
  (Set.pi univ fun _ : V => K).indicator (fun y => ∏ i,
    atom C (p i) (q i) (Z i (t i) (y i) - Z (c.pred i) (t i) (y (c.pred i)))) z

def integral (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (C : ℝ)
    (p q : V → ℝ) (G : Set (V → ℝ)) :=
  ∫⁻ t in G, ∫⁻ z, product c K Z C p q t z ∂Measure.pi (fun _ => volume)

lemma scale {p q : ℝ} (cp : 1 ≤ C) (pp : 0 < p) (qp : 0 < q) (z : PhasePoint) :
    atom C p q z ≤ ENNReal.ofReal (C^7) * atom 1 (C^2*p) (C*q) z := by
  have c₀ := zero_lt_one.trans_le cp
  unfold atom
  rw [one_mul,one_mul]
  by_cases h : z ∈ Lag.box (C*p) (C*q)
  · have l := Lag.box_mem.mp h
    have u := mul_le_mul_of_nonneg_right (le_self_pow₀ cp (by decide : 2 ≠ 0)) pp.le
    rw [indicator_of_mem h,indicator_of_mem (Lag.box_mem.mpr ⟨l.1.trans u,l.2⟩),
      ←ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (by field_simp))
  rw [indicator_of_notMem h]
  exact bot_le

lemma priced (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion)
    (h : Lag.Scales C p q) (G : Set (V → ℝ)) :
    integral c K Z C p q G ≤ ENNReal.ofReal ((C^7)^Fintype.card V) *
      bill c K Z (posScale C p) (velScale C q) G := by
  unfold integral bill score
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun t => ?_
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  unfold product CycleBox.weight
  by_cases a : z ∈ Set.pi univ (fun _ : V => K)
  · have cp := h.cp
    rw [indicator_of_mem a,indicator_of_mem a,ENNReal.ofReal_pow (by positivity : 0 ≤ C^7),
      ←Finset.card_univ,← Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => scale h.one (h.pos i) (h.vel i) _
  rw [indicator_of_notMem a]
  exact bot_le

lemma negative (cp : 1 ≤ C) {p q t : ℝ} (h : t < 0 → |t| *q ≤ C*p) :
    trueTime (C^2*p) (C*q) t := by
  intro l
  exact le_trans (by ring_nf;exact le_rfl : |t| *(C*q) ≤ C*(|t| *q))
    ((mul_le_mul_of_nonneg_left (h l) (zero_le_one.trans cp)).trans_eq (by ring))

end
end CoulombR12.OccupiedCycle
