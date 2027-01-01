import CoulombR12.TwoScales.Read

/-! The ordinary or restored tree law is independent of the choice and bins of the two omitted chords. -/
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

variable {B₀ : SimpleGraph r.J.verts} {s₀ : Slots B₀ (I ⊕ Fin 2)}
    {t₀ : Pins.Times n} {d₀ : Pattern n I} {p₀ : I → RoughPin}
    {a₀ : Index n I} {r₀ : I → Bool} {b : Index n (Fin 2)}

/-- Reference density of a fixed tree-scale choice. -/
def treeRate (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (H D : ℝ)
    (a₀ : Index n I) (r₀ : I → Bool) (i : I) :=
  if r₀ i then TwoFee.bridge A.Tbar F.base.T (TwoFee.gate F w H)
    (p (spanR F.base w.β) (a₀ i) + boxScaleP0 n D) (q (a₀ i))
  else TreeVolume.free n (infR F.base w.β) (spanR F.base w.β) A.Tbar F.base.T A.A

lemma law (s : Slots B (I ⊕ Fin 2))
    (l : d₀.Legal (spanR F.base w.β) (TwoFee.gate F w H) μ D)
    (hp : 0 ≤ H) :
    (l.deck s (gate_one F w hp)).ρ F w A n = treeRate F w A H D d₀.tree d₀.restored := by
  funext i
  rw [Deck.ρ,l.P,l.q,treeRate]
  dsimp only [Pattern.enlarged,Pattern.Legal.deck]
  by_cases h : d₀.restored i = true
  · simp only [ite_eq_left h]
    rfl
  simp only [ite_eq_right h]

lemma Before.data (x : Before h r s₀ t₀ p₀ d₀.restored)
    (u : d₀.Accepts (spanR F.base w.β) (TwoObserved.phase h r s₀ t₀))
    (l : d₀.Legal (spanR F.base w.β) (TwoFee.gate F w H) μ D)
    (hp : 0 ≤ H) :
    TwoObserved.Data h r (l.deck s₀ (gate_one F w hp)) t₀ p₀ := by
  refine ⟨x.dates,?_,x.plain⟩
  intro j
  rw [l.q]
  exact u j

def anchored (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (H D : ℝ)
    {U : Full n} {r : Route w U} (g : Mount r) (a₀ : Index n (Others g.slot))
    (r₀ : Others g.slot → Bool) (i : Core r.q r.J) :=
  if h : i = g.slot then Volume.ordinaryLaw w F.base A D r.q g.slot.val
  else pinLaw (treeRate F w A H D a₀ r₀) ⟨i,h⟩

lemma anchor_law {c : Pick r} {b : Pattern n (Others g.slot)}
    (l : b.Legal (spanR F.base w.β) (TwoFee.gate F w H) μ₁ D) (hp : 0 ≤ H) :
    TwoUpper.Laws (l.deck (aside g c) (gate_one F w hp)) A D
      (anchored F w A H D g b.tree b.restored) := by
  constructor
  · rw [anchored,dite_eq_left rfl]
  intro i
  rw [anchored,dite_eq_right i.property,law _ l hp]

end
end CoulombR12.TwoScales
