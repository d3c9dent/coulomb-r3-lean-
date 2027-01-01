import CoulombR12.FreeFactor.Projection

/-! Low-weight estimate for each fixed tree-scale choice, with the fundgap selection before projection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeFactor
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
open TwoScales (Index Table form Before TreeBins treeRate)
open TwoLower (Origin Sizes)
open TwoWeights (amount event localFactor)
open TwoImages (Retained)
set_option synthInstance.maxSize 2500
variable {n k : ℕ} {a σ H D d M R ε : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {cal : Calibration F.base} {h : History F w A n μ₀}
    {U : Full n} {r : Route w U} {p₀ : Seat r} {c : Pick r}
    {a₀ : Index n (Core r.q r.J)} {r₀ : Core r.q r.J → Bool}
    {v : TreeVolume.Times r.q} {z : TwoWeights.omitted r → ℝ}
    {y₀ : Config (Core r.q r.J)} {T : Set (Pins.Times n)}
    {i : Table F r a₀ r₀ H μ₀ D}

variable (u : Restriction p₀ cal A a₀ r₀ H D d M ε)
    (m : Sizes F w A n k D H R) (card : Fintype.card r.J.verts ≤ k)

namespace Restriction

/-- Admitting configurations on the original compact projection; the
selected pair and bins may differ at each point of the omitted fibre. -/
def Recorded (h : History F w A n μ₀) (y : Config (Core r.q r.J))
    (T : Set (Pins.Times n)) (v : TreeVolume.Times r.q) :=
  Origin h r p₀ cal D d M y ∧
  ∀ z ∈ event r T v, ∃ i, Point h p₀ cal d M ε i y v z ∧
    (y,chosen i.val.1 z) ∈ u.keep i

include m in
/-- When all eligible chord projections are kept, the failed interval
test itself supplies such a recorded pair, including both bins. -/
lemma record (o : Origin h r p₀ cal D d M y₀) (rk : 2 ≤ graphNullity r.J.coe)
    (gap : ∀ z ∈ event r T v, TwoLower.Separation h r ε (Specification.stitch r.q (v,z)))
    (p : ∀ z ∈ event r T v, ∀ c, PinsAt h p₀ c a₀ r₀ y₀ v z)
    (retain : ∀ z ∈ event r T v, ∀ i, Point h p₀ cal d M ε i y₀ v z →
      (y₀,chosen i.val.1 z) ∈ u.keep i) : u.Recorded h y₀ T v := by
  refine ⟨o,?_⟩
  intro z l
  obtain ⟨E,ne,Δ,cy,sub,q,e,j,f,b,t⟩ := gap z l
  obtain ⟨c,k₀⟩ := TwoLayout.pair o.source o.low o.host rk cy sub ne q j b t
  have a₁ := p z l c
  have du := m.small.trans (show μ₀ ≤ 1/18 by norm_num [μ₀,Tree.d₀,Fan.η])
  obtain ⟨i,rfl,s⟩ := TwoScales.choose (c:=c) a₁.pre m.ready
    (TwoLayout.original p₀ c) a₁.tree m.hp du
  have y : Point h p₀ cal d M ε i y₀ v z := ⟨o,a₁,s,k₀⟩
  exact ⟨i,y,retain z l i y⟩

def bill := TwoLower.majorant (u.block m card)
def J := ⨆ i, (u.block m card i).J

lemma dominates (l : u.Recorded h y₀ T v) :
    localFactor h r M T v ≤ u.bill m card y₀ := by
  apply TwoLower.dominate m card l.1
  intro z b
  obtain ⟨i,j,k⟩ := l.2 z b
  exact ⟨i,j.gap,u.input m card j.pins j.fits k⟩

theorem volume :
    Measurable (u.bill m card) ∧
    integrate (pinLaw (treeRate F w A H D a₀ r₀)) (u.bill m card) ≤
      TwoPowers.constant F w A k * TwoPowers.log n ^ (k+6) *
        TwoPowers.power n w μ₀ * u.J m card := by
  obtain ⟨b,c⟩ := TwoLower.volume (u.block m card)
  exact ⟨b,c.trans (TwoPowers.low m.ready ((TwoScales.core_size r).trans card)
    (TwoScales.card r a₀ r₀ _ _ _ _))⟩

end Restriction

end
end CoulombR12.FreeFactor
