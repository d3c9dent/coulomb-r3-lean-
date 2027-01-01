import CoulombR12.TwoScales.Grid

/-! True scales and exactly the two enlargement rules of the local two-chord integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select Source)
open TwoLayout (cycle positions aside graph tips chosen)
open TwoIntegral (History)
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
open TwoChords.Residence (base)
open Spread (PairBin)
set_option synthInstance.maxSize 900
variable {n k : ℕ} {a σ H D d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {B : SimpleGraph V}
    {s : Slots B (I ⊕ Fin 2)} {y : PhasePoint} {i : PairBin n}
    {U : Full n} {r : Route w U} {g : Mount r}

abbrev Index (n : ℕ) (I : Type) := I → PairBin n

/-- The tree choice is made before the two chord choices, so its
reference measure is independent of both the pair and its scale bins. -/
structure Pattern (n : ℕ) (I : Type) where
  tree : Index n I
  restored : I → Bool
  extra : Index n (Fin 2)

namespace Pattern
variable (d₀ : Pattern n I)

def raw (R : ℝ) (j : I ⊕ Fin 2) := p R (Sum.elim d₀.tree d₀.extra j)
def speed (j : I ⊕ Fin 2) := q (Sum.elim d₀.tree d₀.extra j)
def enlarged (R μ D : ℝ) (j : I ⊕ Fin 2) :=
  match j with
  | .inl i => if d₀.restored i then d₀.raw R j + boxScaleP0 n D else d₀.raw R j
  | .inr _ => TwoFee.lifted n μ (d₀.raw R j)

def Accepts (R : ℝ) (Y₀ : I ⊕ Fin 2 → PhasePoint) :=
  ∀ j, TwoFee.Bin n (Y₀ j) (d₀.raw R j) (d₀.speed j)

structure Legal (R E μ D : ℝ) : Prop where
  pp : ∀ j, 0 < d₀.enlarged R μ D j
  qp : ∀ j, 0 < d₀.speed j
  qt : ∀ j, d₀.speed j ≤ 1
  fit : ∀ j, d₀.enlarged R μ D j ≤ E * d₀.speed j

lemma large {j : I ⊕ Fin 2} (np : 0 < (n:ℝ)) :
    d₀.raw R j ≤ d₀.enlarged R μ D j := by
  cases j with
  | inl i =>
    dsimp only [enlarged]
    split
    · exact le_add_of_nonneg_right (boxScaleP0_pos np).le
    exact le_rfl
  | inr i => exact le_max_left ..

lemma little (j : I ⊕ Fin 2) (c : thick μ n ≤ d₀.speed j) (b : boxScaleP0 n D ≤ d₀.speed j)
    (h : 0 ≤ d₀.raw R j) :
    d₀.enlarged R μ D j ≤ d₀.raw R j + d₀.speed j := by
  cases j with
  | inl i =>
    dsimp only [enlarged]
    split
    · exact add_le_add le_rfl b
    exact le_add_of_nonneg_right ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans c)
  | inr i =>
    exact max_le (le_add_of_nonneg_right ((Real.rpow_nonneg (Nat.cast_nonneg _) _).trans c))
      (c.trans (le_add_of_nonneg_left h))

lemma legal {Y₀ : I ⊕ Fin 2 → PhasePoint} (b : d₀.Accepts (spanR F.base w.β) Y₀)
    (m : ∀ j, TreeVolume.Mark n (spanR F.base w.β) (Y₀ j))
    (d : D ≤ 1/18) (hp : 0 ≤ H) (c : thick μ n ≤ (n:ℝ)^(-(1/3:ℝ))) :
    d₀.Legal (spanR F.base w.β) (TwoFee.gate F w H) μ D := by
  have qp (j) := (m j).qp.trans_le (b j).q₁
  have pp (j) := (m j).pos.trans_le (b j).p₁
  refine ⟨fun j => (pp j).trans_le (d₀.large (m j).npos),qp,fun _ => min_le_left ..,?_⟩
  intro j
  refine (d₀.little j ((c.trans (m j).low).trans (b j).q₁)
    ((cube (m j) d).trans (b j).q₁) (pp j).le).trans ?_
  have r₀ : d₀.raw (spanR F.base w.β) j ≤ (spanR F.base w.β+2)*d₀.speed j :=
    TwoScales.radius (m j) (b j)
  refine (add_le_add r₀ le_rfl).trans ?_
  rw [← add_one_mul]
  apply mul_le_mul_of_nonneg_right _ (qp j).le
  unfold TwoFee.gate
  linarith

end Pattern

end
end CoulombR12.TwoScales
