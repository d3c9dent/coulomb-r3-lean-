import CoulombR12.Interior.Order
import CoulombR12.Interior.Mass

/-! One absolute average, then the marked section bounds, then the ordinary masses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Measured (Data Ready anchor times points)
variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (step : Opened a₀ γ root S j)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    (width : 2 ≤ C₀) (h₁ : p ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (h₂ : p ∈ closedBall (history Q 0 root) (boxScaleP0 n v))
open scoped CoulombR12.Volume
open Volume (laws)
variable (hr : root ∈ a₀.J.verts) {E : Set PhasePoint} {g : Ed a₀.q → RoughPin}
    {Y : ℝ≥0∞} {f : (Ed a₀.q → RoughPin) → ℝ≥0∞}
variable {U : Set (PhasePoint × Seeds.Inner (Seeds.internal a₀))}
    (m : MeasurableSet U)
    (live : ∀ p g z, z ∈ sectionOf (Seeds.internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L root p g z)

/-- A necessary restriction on the new phase at fixed ordinary internal
measurements. Its dependence on these measurements need not be measurable. -/
def Limit (a₀ : Specification.Route w H) (U : Set (PhasePoint × Seeds.Inner (Seeds.internal a₀)))
    (Y : ℝ≥0∞) :=
  ∀ g, ∃ R : Set PhasePoint, MeasurableSet R ∧ volume R ≤ Y ∧
    ∀ p g' z, MixedPins.equal (marks a₀) g g' → z ∈ sectionOf (Seeds.internal a₀) U p g' → p ∈ R

def fee (a₀ : Specification.Route w H) (A : Graph.Settings) (v : ℝ) :=
  size (Cuts.diameter A n v 1) * Measured.saving n ^ (marks a₀).card

include r₀ pr width hr m live in
lemma portion (l : Limit a₀ U Y) (g : Ed a₀.q → RoughPin) :
    lmarginal (laws w cal A v L a₀.F) (marks a₀) (value (Seeds.internal a₀) U) g ≤
      fee a₀ A v * Y := by
  obtain ⟨R,mR,y,h⟩ := l g
  refine le_trans ?_ (mul_le_mul_right y _)
  apply bound m _ mR
  intro p
  by_cases a : p ∈ R
  · rw [indicator_of_mem a]
    refine fold (o:=o) (β:=β) (p:=p) r₀ pr width hr (measurable_slice m p) ?_
    intro q _ nz
    have k := live p q
    obtain ⟨z,e⟩ := nonempty_of_measure_ne_zero nz
    exact ⟨⟨z,k z e⟩,fibre r₀ pr width hr k⟩
  rw [indicator_of_notMem a]
  unfold lmarginal
  refine le_trans (lintegral_mono (g:=fun _ => (0:ℝ≥0∞)) ?_) (by simp)
  intro y
  let q := updateFinset g (marks a₀) y
  have e : MixedPins.equal (marks a₀) g q := by
    intro j u
    simp [q,updateFinset_def,u]
  have empty : sectionOf (Seeds.internal a₀) U p q = ∅ :=
    eq_empty_of_forall_notMem fun z b => a (h p q z e b)
  change volume (sectionOf _ U p q) ≤ 0
  apply le_of_eq
  rw [empty,measure_empty]

include r₀ pr width hr m live in
theorem combined (l : Limit a₀ U Y) :
    (volume.prod (innerLaw (laws w cal A v L a₀.F) (Seeds.internal a₀))) U ≤
      fee a₀ A v * Y *
        Restriction.mass (laws w cal A v L a₀.F) (Seeds.internal a₀ \ marks a₀) := by
  rw [integrate _ m]
  refine Restriction.const_margin (Finset.filter_subset _ _) (measurable_value m) ?_
  exact fun q _ => portion r₀ pr width hr m live l q

end
end CoulombR12.Interior
