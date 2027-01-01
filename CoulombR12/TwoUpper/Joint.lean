import CoulombR12.TwoUpper.Mass

/-! Joint Borel majorant under recombination of the heavy and remaining tree pins. -/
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

/-- Pull back to the original retained pins. This is a Borel function
of every tree pin and of the averaged initialization. -/
def charge (b₁ : Deck (CoreGraph.outside (graph (Seat.zero r) c)
    (TwoIntegral.rest g.left g.right)) (Others g.slot) (TwoFee.gate F w H))
    (cal : Calibration F.base) (A : Graph.Settings) (Y : ℝ)
    (K : Set (Base × Joint r.J.verts)) (z : (Core r.q r.J → RoughPin) × PhasePoint) :=
  bill b₁ cal A Y K (z.1 g.slot,z.2) (fun i => z.1 i.val)

lemma merge_charge :
    charge b₁ cal A Y K (merge g.slot j p₁,x₁) = bill b₁ cal A Y K (j,x₁) p₁ := by
  unfold charge
  dsimp only
  rw [merge_same,show (fun i : Others g.slot => merge g.slot j p₁ i.val) = p₁ from
    funext (merge_other g.slot j p₁)]

namespace Slice
variable (q : Slice b₁ cal A D d m₀ Y M Q K)
include q

lemma bill_m {Ω : Type} [MeasurableSpace Ω] {U₀ : Ω → Base}
    {P : Ω → Others g.slot → RoughPin} (m : Measurable U₀) (l : Measurable P) :
    Measurable (fun i => bill b₁ cal A Y K (U₀ i) (P i)) := by
  apply Paper.excess_m ((measurable_tensor b₁.measurable).comp l)
  apply Measurable.mul measurable_const
  exact Measurable.lintegral_prod_right' (ν:=volume)
    (test_m (b₁:=b₁) (cal:=cal) (Y:=Y) (Ω:=Ω × (Fin 2 → ℝ))
      q.borel_set (m.comp measurable_fst)
      ((planted_m (F:=F) (g:=g) (cal:=cal) (Y:=Y) m l).comp measurable_fst)
      (b₁.s.allTimes_m.comp (((Paper.clocks_m.comp l).comp measurable_fst).prodMk measurable_snd)))

lemma charge_m : Measurable (charge b₁ cal A Y K) := by
  unfold charge
  apply q.bill_m (Ω:=(Core r.q r.J → RoughPin) × PhasePoint) (U₀:=fun z => (z.1 g.slot,z.2)) (P:=fun z i => z.1 i.val)
  · exact ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  exact Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst

end Slice

end
end CoulombR12.TwoUpper
