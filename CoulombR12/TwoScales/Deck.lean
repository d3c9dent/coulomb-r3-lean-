import CoulombR12.TwoScales.Pattern

/-! Build the exact retained slots and scales from the two dyadic arrays with no cover selected in advance. -/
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

namespace Pattern
variable {E : ℝ} {d₀ : Pattern n I} (l : d₀.Legal R E μ D)
    (s : Slots B (I ⊕ Fin 2))

def left (s : Slots B (I ⊕ Fin 2)) (j : I ⊕ Fin 2) := (s.edge j).exists_rep.choose.1
def right (s : Slots B (I ⊕ Fin 2)) (j : I ⊕ Fin 2) := (s.edge j).exists_rep.choose.2
lemma endpoints (j : I ⊕ Fin 2) : s.edge j = s(left s j, right s j) :=
  (s.edge j).exists_rep.choose_spec.symm

def Legal.scale (l : d₀.Legal R E μ D) (s : Slots B (I ⊕ Fin 2)) (h : 1 ≤ E) :
    TwoIntegral.Scales V E where
  p := s.fill 1 (d₀.enlarged R μ D)
  q := s.fill 1 d₀.speed
  tag := fun _ => univ
  meas := fun _ => MeasurableSet.univ
  pp := by
    intro e
    by_cases a : e ∈ B.edgeFinset
    · obtain ⟨i,rfl⟩ := s.pick a
      rw [s.fill_edge]
      exact l.pp i
    rw [s.fill_out _ _ a]
    exact zero_lt_one
  qp := by
    intro e
    by_cases a : e ∈ B.edgeFinset
    · obtain ⟨i,rfl⟩ := s.pick a
      rw [s.fill_edge]
      exact l.qp i
    rw [s.fill_out _ _ a]
    exact zero_lt_one
  qt := by
    intro e
    by_cases a : e ∈ B.edgeFinset
    · obtain ⟨i,rfl⟩ := s.pick a
      rw [s.fill_edge]
      exact l.qt i
    rw [s.fill_out _ _ a]
  fit := by
    intro e
    by_cases a : e ∈ B.edgeFinset
    · obtain ⟨i,rfl⟩ := s.pick a
      rw [s.fill_edge,s.fill_edge]
      exact l.fit i
    rw [s.fill_out _ _ a,s.fill_out _ _ a,mul_one]
    exact h

def Legal.deck (l : d₀.Legal R E μ D) (s : Slots B (I ⊕ Fin 2)) (h : 1 ≤ E) :
    Deck B I E :=
  ⟨s,left s,right s,endpoints s,l.scale s h,d₀.raw R,d₀.restored⟩

variable (e : 1 ≤ E)
lemma Legal.P (l : d₀.Legal R E μ D) (j : I ⊕ Fin 2) :
    (l.deck s e).P j = d₀.enlarged R μ D j :=
  s.fill_edge 1 (d₀.enlarged R μ D) j

lemma Legal.q (l : d₀.Legal R E μ D) (j : I ⊕ Fin 2) :
    (l.deck s e).q j = d₀.speed j :=
  s.fill_edge 1 d₀.speed j

lemma Legal.priced (l : d₀.Legal R E μ D) : (l.deck s e).priced n μ D := by
  constructor
  · intro i
    rw [l.P]
    rfl
  intro i
  rw [l.P]
  rfl

lemma Legal.fixed {B : SimpleGraph r.J.verts} (s : Slots B (I ⊕ Fin 2))
    (l : d₀.Legal R (TwoFee.gate F w H) μ D) (hp : 0 ≤ H) :
    TwoObserved.Fixed (l.deck s (gate_one F w hp)) n μ D :=
  ⟨l.priced ..,fun _ => rfl⟩

end Pattern

end
end CoulombR12.TwoScales
