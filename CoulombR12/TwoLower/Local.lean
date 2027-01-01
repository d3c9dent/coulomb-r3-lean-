import CoulombR12.TwoLower.Origin

/-! The ordered pair may depend on the omitted times. Union first, then take the two marginals and the free-volume integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLower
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
variable {h₀ : History F w A n μ₀} {p₀ : Seat r}
    {b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H)}
    {y₀ : Config (Core r.q r.J)}
open TwoObserved (joint Low Fixed)
open TwoIntegral (lowIntegral delay)
open TwoWeights (localFactor amount event)
variable {D : ℝ} {K : Set (Joint r.J.verts)} {T : Set (Pins.Times n)}

variable {ρ : Core r.q r.J → RoughPin → ℝ≥0∞} {Ω : Type} [Fintype Ω] {ε : ℝ}
    {s : Ω → Block p₀ H ρ cal A D d M R ℓ}

def majorant (s : Ω → Block p₀ H ρ cal A D d M R ℓ) :=
  fun y => amount n w 0 * ∑ i, (s i).f y

theorem volume (s : Ω → Block p₀ H ρ cal A D d M R ℓ) :
    Measurable (majorant s) ∧
    integrate (pinLaw ρ) (majorant s) ≤
      amount n w 0 * (Fintype.card Ω : ℝ≥0∞) *
        cost F w A n (Fintype.card (Core r.q r.J)) μ₀ * ⨆ i, (s i).J :=
  finite_sum (fun i => (s i).measurable) (fun i => (s i).volume)

theorem dominate (m : Sizes F w A n k D H R)
    (card : Fintype.card r.J.verts ≤ k) (o : Origin h₀ r p₀ cal D d M y₀)
    (record : ∀ z ∈ event r T v, ∃ i,
      ℓ ≤ TwoLayout.width (s i).c (Specification.stitch r.q (v,z)) ∧
      Input h₀ (s i) y₀ v z) :
    localFactor h₀ r M T v ≤ majorant s y₀ := by
  apply o.source.sum (sets:=fun i => subset h₀ (s i).b cal d M R ℓ (s i).K y₀ v) (.inl rfl)
  · intro z l
    obtain ⟨i,g,b⟩ := record z l
    exact ⟨i,o.witness m card g b⟩
  exact fun i => (s i).slice.bound m.ready m.hp

/-- At each choice of omitted dates, a possibly different cycle and
separated pair of times witnesses the failure of the interval test. -/
def Separation (h : History F w A n μ₀) (r : Route w U) (ε : ℝ) (t₀ : Pins.Times n) :=
  ∃ (E : Finset (Sym2 (Fin n))) (ne : E.Nonempty) (Δ : ℝ),
  loopSet ⊤ E ∧ (↑E : Set _) ⊆ (Seeds.graphOf r).edgeSet ∧
  (n:ℝ)^(-(2*ε)) ≤ Δ * cycleMinWeight (Graph.sums F.base A (labels h.hn h.hc) h.P.t₁) E ne ∧
  ∃ e ∈ E, ∃ f ∈ E, Δ / 3 ≤ t₀ f - t₀ e

theorem fundamental (m : Sizes F w A n k D H R)
    (card : Fintype.card r.J.verts ≤ k) (o : Origin h₀ r p₀ cal D d M y₀)
    (rk : 2 ≤ graphNullity r.J.coe)
    (s : Ω → Block p₀ H ρ cal A D d M R (TwoIntegral.delay n (3*w.g) ε))
    (gap : ∀ z ∈ event r T v, Separation h₀ r ε (Specification.stitch r.q (v,z)))
    (record : ∀ z ∈ event r T v, ∀ c : Pick r,
      TwoIntegral.delay n (3*w.g) ε ≤ TwoLayout.width c (Specification.stitch r.q (v,z)) →
      ∃ i, (s i).c = c ∧ Input h₀ (s i) y₀ v z) :
    localFactor h₀ r M T v ≤ majorant s y₀ := by
  apply dominate m card o
  intro z a
  obtain ⟨E,ne,Δ,cy,sub,q,e,u,f,b,t⟩ := gap z a
  obtain ⟨c,h⟩ := TwoLayout.pair o.source o.low o.host rk cy sub ne q u b t
  obtain ⟨i,p,l⟩ := record z a c h
  exact ⟨i,p.symm ▸ h,l⟩

end
end CoulombR12.TwoLower
