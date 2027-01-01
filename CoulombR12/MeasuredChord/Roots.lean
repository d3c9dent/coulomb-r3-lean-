import CoulombR12.MeasuredChord.Common

/-! Both absolute paths coincide before comparing the histories on their common prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MeasuredChord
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
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}
    {B : (Ed a₀.q → RoughPin) → Prop} {g g' : Ed a₀.q → RoughPin}
    (off : Plain a₀ h.slot.val) (sz : (internal a₀).card ≤ J₀)
    (pn : FineGate.Sizes F w Z χ k b J₀ n)
open Specification (twig)
open ChordFlight (spoke spoke_adj)
open SelectedPins (pin cost)

open OneChord (join spine others onTree Path)
open AnchorVolume (admits restricted Sections)
open TreeVolume (Config)
open AnchorFlight (Board Setup Peak date motion fee estimate measured board paper_sizes)
open Restoration (R Rp)
open CoulombR12.Tree (μ₀ μ₁)
variable {N Q₀ M₁ Y K : ℝ} {J : ℝ≥0∞}
    {E : Set (Config (spine a₀) × PhasePoint)} {q : RoughPin}
    {u v₀ : spine a₀ → RoughPin} {z' z'' : PhasePoint}
    {U : RoughSpatialField} {m₁ : ℕ}
    {clock : (spine a₀ → RoughPin) → ℝ}
    (mp : 0 ≤ M₁) (wide : 2*w.p.lam ≤ μ₀)
    (bd : Board w (B:=F.extended) cal A.A Z M₁ μ₁ (A.ψ/1000) μ₀ n m₁)
    (card : Fintype.card a₀.J.verts ≤ m₁)
    (fld : TreeVolume.Kick.FieldOnInterval F.extended U)

lemma same (h : Anchor.Mount a₀) (cal : Calibration F.base) (Z : ℝ)
    (U : RoughSpatialField) (hu : u h.slot = v₀ h.slot) (z : PhasePoint)
    (x : a₀.J.verts) (no : ¬h.free x) (t : ℝ) :
    h.walkOnInterval F.extended U (motion h.toFrame (B:=F.extended) cal Z n u z) u x t =
      h.walkOnInterval F.extended U (motion h.toFrame (B:=F.extended) cal Z n v₀ z) v₀ x t := by
  rw [motion_eq h cal Z hu z]
  by_cases eq : x = h.left
  · rw [eq,Anchor.Frame.walk_leftOnInterval,Anchor.Frame.walk_leftOnInterval]
  have eq' : x = h.right := by by_contra e; exact no ⟨eq,e⟩
  rw [eq',Anchor.Frame.walk_rightOnInterval,Anchor.Frame.walk_rightOnInterval]

variable (two : 2*(fee (B:=F.extended) cal M₁ m₁*R (2*μ₁) n) ≤ boxScaleP0 n μ₁)

include mp wide bd card fld two in
lemma together (o : Center F w cal A Z M₁ Q₀ h P u z₁)
    (o' : Center F w cal A Z M₁ Q₀ h Q v₀ z₂)
    (hu : u h.slot = v₀ h.slot) (close : ‖z'-z₁‖ ≤ R (2*μ₁) n)
    (close' : ‖z'-z₂‖ ≤ R (2*μ₁) n) (x : a₀.J.verts) (no : ¬h.free x) :
    Near P Q (code a₀ x) (ChordFlight.fee₀ F w Z k b * boxScaleP0 n μ₁) := by
  intro t g
  have e : -F.extended.Tbar ≤ t := (neg_nonpos.mpr F.ha.le).trans g.1
  have a := (comparison mp wide bd card fld o close).close x t ⟨e,(le_min_iff.mp g.2).1⟩
  have c := (comparison mp wide bd card fld o' close').close x t ⟨e,(le_min_iff.mp g.2).2⟩
  rw [same h cal Z U hu z' x no t,Anchor.Mount.actual_now _ _ g.1,←dist_eq_norm,dist_comm] at a
  rw [Anchor.Mount.actual_now _ _ g.1,←dist_eq_norm] at c
  have h₁ : 0 ≤ boxScaleP0 n μ₁ := by unfold boxScaleP0; positivity
  refine (dist_triangle _ (h.walkOnInterval F.extended U (motion h.toFrame
    (B:=F.extended) cal Z n v₀ z') v₀ x t) _).trans ((add_le_add a c).trans ?_)
  rw [←two_mul]
  exact two.trans (le_mul_of_one_le_left h₁ (fee_one ..))

end
end CoulombR12.MeasuredChord
