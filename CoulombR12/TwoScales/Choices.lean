import CoulombR12.TwoScales.Law

/-! Enumerate all ordered chord pairs and admissible dyadic scale bins. Bound the tree and chord choice counts separately. -/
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

/-- The full finite index before discarding unused choices. -/
abbrev Choices (r : Route w U) := Pick r × Index n (Fin 2)
def form (a₀ : Index n I) (r₀ : I → Bool) (x : Choices r) : Pattern n I :=
  ⟨a₀,r₀,x.2⟩

abbrev Codes (r : Route w U) (a₀ : Index n I) (r₀ : I → Bool) (R E μ D : ℝ) :=
  {x : Choices r // (form a₀ r₀ x).Legal R E μ D}

abbrev Table (F : FlowData a σ) (r : Route w U)
    (a₀ : Index n I) (r₀ : I → Bool) (H μ D : ℝ) :=
  Codes r a₀ r₀ (spanR F.base w.β) (TwoFee.gate F w H) μ D

lemma choose {c : Pick r} (x : Before h r s₀ t₀ p₀ r₀)
    (k₀ : Available F w A n) (sub : B₀ ≤ r.J.coe)
    (t : TreeBins h r s₀ t₀ a₀) (hp : 0 ≤ H) (du : D ≤ 1/18) :
    ∃ i : Table F r a₀ r₀ H μ D, i.val.1 = c ∧
      (form a₀ r₀ i.val).Accepts (spanR F.base w.β) (TwoObserved.phase h r s₀ t₀) := by
  obtain ⟨b,p⟩ := x.choose_chords k₀ sub t
  exact ⟨⟨(c,b),x.legal k₀ sub hp du p⟩,rfl,p⟩

lemma index_size [DecidableEq I] :
    Fintype.card (Index n I) = (Spread.count n)^(2*Fintype.card I) := by
  rw [Fintype.card_fun,Fintype.card_prod]
  simp only [Spread.Bin,Fintype.card_fin,pow_mul,sq]

lemma core_size (r : Route w U) : Fintype.card (Core r.q r.J) ≤ Fintype.card r.J.verts := by
  let e := (actualLayout (Seat.zero r)).index
  exact Fintype.card_le_of_injective (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)

lemma others_size (g : Mount r) : Fintype.card (Others g.slot) ≤ Fintype.card r.J.verts :=
  (Fintype.card_le_of_injective (fun i : Others g.slot => i.val) Subtype.val_injective).trans
    (core_size r)

lemma card (r : Route w U) (a₀ : Index n I) (r₀ : I → Bool) (R E μ D : ℝ) :
    Fintype.card (Codes r a₀ r₀ R E μ D) ≤ w.g^2 * (Spread.count n)^4 := by
  have b : Fintype.card (Codes r a₀ r₀ R E μ D) ≤ Fintype.card (Choices r) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine b.trans ?_
  rw [Fintype.card_prod,index_size,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (TwoWeights.count r).le

end
end CoulombR12.TwoScales
