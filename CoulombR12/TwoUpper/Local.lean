import CoulombR12.TwoUpper.Marginal

/-! Sum the omitted-time laws before projection and average over the complete initialization ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoUpper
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
variable {n k : ℕ} {a σ H d μ M Q R δ t ℓ Y : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ}
    {U : Full n} {r : Route w U} {c : Pick r} {g : Mount r}
    {I : Type} [Fintype I] {B : SimpleGraph r.J.verts}
    {b : Deck B I (TwoFee.gate F w H)}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {z : TwoWeights.omitted r → ℝ}
    {L : r.J.verts → ℝ → PhasePoint} {v : TreeVolume.Times r.q}
    {Z : r.J.verts → PhasePoint} {τ : Sym2 r.J.verts → ℝ}
variable {h₁ : History F w A n μ₁}
    {b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c) (TwoIntegral.rest g.left g.right))
      (Others g.slot) (TwoFee.gate F w H)}
    {j : RoughPin} {p₁ : Others g.slot → RoughPin} {x₀ x₁ : PhasePoint} {m₀ : ℝ}
    {clock : (Core r.q r.J → RoughPin) → ℝ} {y₁ : Config (Core r.q r.J)}
set_option synthInstance.maxSize 900
open TwoObserved (Fixed rad scene planted fixedJoint)
open TwoIntegral (highIntegral)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set ((RoughPin × PhasePoint) × Joint r.J.verts)} {T : Set (Pins.Times n)} {m : ℕ}
    {u : RoughPin × PhasePoint} {E : Set (Config (Core r.q r.J) × PhasePoint)}

variable {ν : Core r.q r.J → Measure RoughPin}
    {C : ℝ≥0∞} {p₂ : Core r.q r.J → RoughPin}

theorem empty (h : History F w A n μ) (q : event r T v = ∅) :
    localFactor h r m₀ T v = 0 := by
  unfold localFactor Seeds.raw Specification.omittedIntegral
  unfold event at q
  rw [q, measure_empty,mul_zero,mul_zero]

variable {Ω : Type} [Fintype Ω] (s : Ω → Block g H ν cal A D d m₀ Y M Q)

def Covers (h : History F w A n μ₁) (y : Config (Core r.q r.J)) (x : PhasePoint)
    (T : Set (Pins.Times n)) (v : TreeVolume.Times r.q) :=
  ∀ z ∈ event r T v, ∃ i, z ∈ (s i).subset h y x v

/-- The choice of Borel majorant precedes the choice of the exterior,
true history, old root and omitted-time event. -/
def Dominates (f : Config (Core r.q r.J) → ℝ≥0∞) :=
  ∀ (h : History F w A n μ₁) (y : Config (Core r.q r.J)) (x : PhasePoint)
    (T : Set (Pins.Times n)) (v : TreeVolume.Times r.q),
    Covers s h y x T v → localFactor h r m₀ T v ≤ f y

theorem local_sum (m₁ : TwoObserved.Range w F cal A Y m₀ n m)
    (a₀ : Available F w A n) (u : Volumes F w A cal m₀ Y m n C)
    (card : Fintype.card r.J.verts ≤ m)
    (hp : 1 ≤ H) (dn : 0 ≤ D) (du : D ≤ 1/18) (qp : 0 < Q) :
    ∃ f, Measurable f ∧ Dominates s f ∧ integrate ν f ≤
      amount n w M * (Fintype.card Ω : ℝ≥0∞) * prefactor F w A g C Q * ⨆ i, (s i).J := by
  have l := fun i => u (s i) hp dn du qp card
  unfold AnchorVolume.Majorant at l
  choose f h using l
  obtain ⟨mf,b⟩ := TwoLower.finite_sum (a₀:=amount n w M)
    (fun i => (h i).1) (fun i => (h i).2.2)
  refine ⟨_,mf,?_,b⟩
  intro t y x T v k
  by_cases e : (event r T v).Nonempty
  · obtain ⟨z,c⟩ := e
    obtain ⟨i,g⟩ := k z c
    have w₀ := g.1
    unfold Point at w₀
    apply w₀.source.sum (sets:=fun j => (s j).subset t y x v) w₀.band.retained k
    intro j
    by_cases p : ((s j).subset t y x v).Nonempty
    · obtain ⟨z,hz⟩ := p
      apply (h j).2.1 y x hz.2.1
      exact fun _ d => (s j).project m₁ card hp a₀ d
    rw [not_nonempty_iff_eq_empty.mp p,measure_empty]
    exact bot_le
  rw [empty t (not_nonempty_iff_eq_empty.mp e)]
  exact bot_le

end
end CoulombR12.TwoUpper
