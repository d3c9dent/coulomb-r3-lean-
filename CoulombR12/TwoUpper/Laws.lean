import CoulombR12.TwoUpper.Enumeration

/-! Finiteness of every tree law, including the true-scale bridge factors. -/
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

/-- The heavy edge has the ordinary law from the anchor estimate.
All remaining edges are charged at their actual fixed tree scales. -/
structure Laws (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (A : Graph.Settings) (D : ℝ) (ν : Core r.q r.J → Measure RoughPin) : Prop where
  heavy : ν g.slot = Volume.ordinaryLaw w F.base A D r.q g.slot.val
  others : ∀ i : Others g.slot, ν i.val = pinLaw (b₁.ρ F w A n) i

lemma Laws.rest (l : Laws b₁ A D ν) :
    Anchor.rest ν g.slot = Measure.pi (pinLaw (b₁.ρ F w A n)) := rest_eq l.others

structure Ready (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (n : ℕ) : Prop where
  free : infR F.base w.β / n ≤ spanR F.base w.β
  sample : Available F w A n
  fees : Volume.OrdinaryFees w F.base A n

theorem ready (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration F.base) (sup : cal.Supply.{0} w.β) :
    ∀ᶠ n in atTop, Ready F w A n := by
  filter_upwards [TwoFee.available F w A cal sup A.tp,Volume.ordinary_fees w F.base A,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (infR F.base w.β))] with n x u v
  have p := x.sample.big
  exact ⟨(div_le_one_of_le₀ v (by linarith)).trans x.sample.rad,x,u⟩

lemma Laws.finite (l : Laws b₁ A D ν) (q : Ready F w A n) (hp : 0 ≤ H)
    (dn : 0 ≤ D) (du : D ≤ 1/18) (i : Core r.q r.J) : IsFiniteMeasure (ν i) := by
  by_cases d : i = g.slot
  · rw [d,l.heavy]
    exact ⟨(q.fees.control r.q dn du g.slot.val).mass.trans_lt ENNReal.ofReal_lt_top⟩
  let j : Others g.slot := ⟨i,d⟩
  change IsFiniteMeasure (ν j.val)
  rw [l.others,pinLaw,Deck.ρ]
  have p := q.sample.sample
  split
  · constructor
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    exact (TwoFee.bridge_total p.start.le p.stop.le (zero_le_one.trans (gate_one F w hp))
      (b₁.b.pp _) (b₁.b.qp _) (b₁.b.qt _)).trans_lt ENNReal.ofReal_lt_top
  exact ⟨(TreeVolume.total_free p.big p.min p.rad q.free p.start p.stop p.pay).trans_lt
    ENNReal.ofReal_lt_top⟩

end
end CoulombR12.TwoUpper
