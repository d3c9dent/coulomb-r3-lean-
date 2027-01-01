import CoulombR12.TwoMotion.Trace
import CoulombR12.TwoSpread.Lower
import CoulombR12.TwoCover.Theorem

/-! Low-weight model integral on the Borel image of a joint projection with a single source history. -/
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

/-- Project the admissible true witnesses simultaneously to all free
phases, retained pin times and both chord dates. -/
def Admissible (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (d M R ℓ : ℝ)
    (u : Joint r.J.verts) :=
  ∃ (h : History F w A n μ₀) (y : Config (Core r.q r.J)) (v : TreeVolume.Times r.q)
    (z : TwoWeights.omitted r → ℝ),
    Low h r p₀ c b₀ cal d M R ℓ y v z ∧ joint F p₀ c y z = u

structure Slice (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (D d M R ℓ : ℝ)
    (K : Set (Joint r.J.verts)) : Prop where
  link : b₀.s = positions p₀ c
  paid : Fixed b₀ n μ₀ D
  borel_set : MeasurableSet K
  valid : ∀ u ∈ K, Admissible b₀ cal A d M R ℓ u

def test (b₀ : Deck (graph p₀ c) (Core r.q r.J) (TwoFee.gate F w H))
    (K : Set (Joint r.J.verts)) :=
  cell b₀.b (graph p₀ c) (allFree F r.J.verts).lines K

namespace Slice
variable (q : Slice b₀ cal A D d M R ℓ K)
include q
lemma measurable : Measurable (uncurry (test b₀ K)) :=
  cell_m (ShortRank.Model.family _) q.borel_set

lemma small : ∀ J τ, test b₀ K J τ ≠ 0 → TwoCover.Small F (graph p₀ c) (graph p₀ c) τ := by
  intro J τ m
  obtain ⟨_,y,_,z,e,g⟩ := q.valid _ (cell_mem m)
  rw [←(show (joint F p₀ c y z).2 = τ from congrArg Prod.snd g)]
  exact e.cover

lemma admitted (hp : 0 ≤ H) :
    ∃ x : r.J.verts, ∃ l : (graph p₀ c).Walk x x, l.IsCycle ∧
      TwoIntegral.Low F w A n (graph p₀ c) l R ℓ b₀.b (test b₀ K) := by
  obtain ⟨x,l,cl,el⟩ := TwoLayout.actual p₀ c 0
  refine ⟨x,l,cl,?_⟩
  intro J τ m
  have a₀ := cell_mem m
  obtain ⟨h,y,v,z,e,g⟩ := q.valid _ a₀
  have e₁ := congrArg Prod.fst g
  have e₂ := congrArg Prod.snd g
  change (joint F p₀ c y z).1 = J at e₁
  change (joint F p₀ c y z).2 = τ at e₂
  refine ⟨?_,?_,(cell_on a₀).le, h,code r,?_,e.none⟩
  · rw [←e₁]
    exact e.box
  · have f := e.wide
    rw [el] at f
    rw [←e₂]
    convert f using 1
    ext e
    simp
  rw [←e₁,←e₂]
  exact e.support q.link q.paid hp

end Slice

end
end CoulombR12.TwoLower
