import CoulombR12.OneChord.Select
import CoulombR12.AnchorVolume.Ordinary

/-! Identification of the conditional marginal and the product over all ordinary tree pins, including the empty product. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneChord
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (r₀ : Ready F w cal A Λ d M ε D Z v C k b n J₁)
    (len : a = A.Tbar) (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open SimpleGraph
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)


open Specification (Core)
open Anchor (merge rest Others)
open AnchorVolume (admits restricted Sections)
abbrev spine (a₀ : Specification.Route w H) := Core a₀.q a₀.J
abbrev others (h : Anchor.Mount a₀) := internal a₀ \ {h.slot.val}

def join (h : Anchor.Mount a₀) (q : RoughPin) (g : Ed a₀.q → RoughPin) :=
  merge h.slot q fun i => g i.val.val

lemma join_m (h : Anchor.Mount a₀) (q : RoughPin) : Measurable (join h q) :=
  Anchor.merge_m measurable_const (Measurable.of_eval fun i => measurable_pi_apply i.val.val)

def coordinates (h : Anchor.Mount a₀) : Others h.slot ≃ (others h) where
  toFun i := ⟨i.val.val,Finset.mem_sdiff.mpr ⟨mem i.val,fun e =>
    i.property (Subtype.ext (Finset.mem_singleton.mp e))⟩⟩
  invFun i := ⟨⟨i.val,(Seeds.inside_mem _).mp (Finset.mem_sdiff.mp i.property).1⟩, fun e =>
    (Finset.mem_sdiff.mp i.property).2 (Finset.mem_singleton.mpr (congrArg Subtype.val e))⟩
  left_inv _ := rfl
  right_inv _ := rfl

def onTree (a₀ : Specification.Route w H) (ν : Ed a₀.q → Measure RoughPin) :=
  fun i : spine a₀ => ν i.val

theorem reindex {I V : Type} [Fintype V] [DecidableEq I] (i : V)
    (D : Finset I) (e : Others i ≃ D)
    (q : RoughPin) (ν : I → Measure RoughPin) [∀ j : D, SigmaFinite (ν j.val)]
    (G : (V → RoughPin) → ℝ≥0∞) :
    lmarginal ν D (fun g => G (merge i q fun j => g (e j).val)) 0 =
      ∫⁻ v, G (merge i q v) ∂Measure.pi (fun j => ν (e j).val) := by
  let μ := fun j : D => ν j.val
  have mp := measurePreserving_piCongrLeft μ e
  rw [lmarginal,← mp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft _ e).measurableEmbedding]
  refine lintegral_congr fun y => congrArg G (congrArg (merge i q) ?_)
  funext j
  simp only [updateFinset_def, dite_eq_left (e j).property]
  exact Equiv.piCongrLeft_apply_apply (fun _ : D => RoughPin) e y j

theorem marginal (h : Anchor.Mount a₀) (q : RoughPin)
    (ν : Ed a₀.q → Measure RoughPin) [∀ i : others h, SigmaFinite (ν i.val)]
    (G : (spine a₀ → RoughPin) → ℝ≥0∞) :
    lmarginal ν (others h) (fun g => G (join h q g)) 0 =
      ∫⁻ v, G (merge h.slot q v) ∂rest (onTree a₀ ν) h.slot :=
  reindex h.slot _ (coordinates h) q ν G

end
end CoulombR12.OneChord
