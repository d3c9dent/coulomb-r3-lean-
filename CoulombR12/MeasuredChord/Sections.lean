import CoulombR12.MeasuredChord.Linked

/-! The admitted union in the anchor-volume lemma is estimated without first selecting a history at each time or velocity. -/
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

variable {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ x₂ : X} {p p' : PhasePoint} {f f' : Ed a₀.q → RoughPin}
    (info : ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁)
    (two : 2*(fee (B:=F.extended) cal M₁ m₁*R (2*μ₁) n) ≤ boxScaleP0 n μ₁)
open ChordFlight (spoke_name restore_name)
open RepeatPins (orient_time)

include off sz mp wide bd card info two in
theorem sections (e : loose a₀ (x₀,y₀)) (compact : IsCompact E)
    (live : ∀ t z, (t,z) ∈ E → Source obs cal d M ε v η k b J₁ h x₀ y₀ L M₁ Q₀ t z) :
    Sections h.slot (onTree a₀ (laws w cal A v L a₀.F)) E (R (2*μ₁) n) K Y
      (fun _ => 1) (cost F w A J₀ n) := by
  have : ∀ i : others h, SigmaFinite (laws w cal A v L a₀.F i.val) :=
    fun i => have := OneChord.finite info.ready off L i; by infer_instance
  intro q _ z _
  refine OneChord.section_cost compact ?_
  refine OneChord.integrate info.ready info.len off sz info.sizes
    (W₀:=Admit obs cal d M ε v η k b J₁ h x₀ y₀ L M₁ Q₀ q z)
    (chk:=info.chk) (m:=m) ?_ ?_ (fun _ => retain live) info.one info.two L e
  · rintro g _ ⟨u,f,v,c,t,j,_,_,rfl⟩
    exact OneChord.facts off info e t (agree j)
  exact fun _ _ _ _ => linked off mp wide bd card (original F) info two

end
end CoulombR12.MeasuredChord
