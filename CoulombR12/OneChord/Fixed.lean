import CoulombR12.OneChord.Rate

/-! The fixed marked and the low-weight implementations, with no restrictions on the other chords. -/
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


variable {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {x₁ x₂ : X} {p p' : PhasePoint} {q : RoughPin} {f f' : Ed a₀.q → RoughPin}
    (info : ChordSection.Info obs cal d M ε v η χ k b J₀ J₁)
open ChordFlight (spoke_name)
open RepeatPins (orient_time)

/-- Once the absolute data are fixed, witnesses and the time of stopping
may still vary together with the ordinary pins. The block alternative
fixes both absolute phases, after the change of the anchor variables. -/
def Admit (obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (h : Anchor.Mount a₀) (x y : a₀.J.verts) (L : Volume.Shell a₀.q)
    (p p' : PhasePoint) (q : RoughPin) (g : Ed a₀.q → RoughPin) (P : GroupSystem n) :=
  ∃ (u : X) (f : Ed a₀.q → RoughPin) (z : PhasePoint),
    Path obs cal d M ε v η χ k b J₁ h x y L u f z ∧
    ChordFlight.PinsAt h v p p' q (obs.paths u) f g ∧ obs.paths u = P

include info off sz in
theorem fixed (e : loose a₀ (x₀,y₀))
    (live : ∀ g, B g → ∃ P, Admit obs cal d M ε v η χ k b J₁ h x₀ y₀ L p p' q g P) :
    allows (laws w cal A v L a₀.F) (others h) 0 (cost F w A J₀ n) B := by
  refine integrate info.ready info.len off sz info.sizes (chk:=info.chk) (m:=m)
    ?_ ?_ live info.one info.two L e
  · rintro g _ ⟨u,f,z,t,y,rfl⟩
    exact facts off info e t y.2.2
  rintro g g' _ _ ⟨u,f,z,t,y,rfl⟩ ⟨u',f',z',t',y',rfl⟩
  exact ChordFlight.linked_sparse info.ready t.data t'.data info.lim off t.small t'.small y y'

include info off sz in
theorem fixed_section (e : loose a₀ (x₀,y₀)) {U : Set (spine a₀ → RoughPin)}
    (mu : MeasurableSet U)
    (live : ∀ g, join h q g ∈ U → ∃ P,
      Admit obs cal d M ε v η χ k b J₁ h x₀ y₀ L p p' q g P) :
    (∫⁻ v', U.indicator (fun _ => 1) (Anchor.merge h.slot q v')
      ∂Anchor.rest (onTree a₀ (laws w cal A v L a₀.F)) h.slot) ≤ cost F w A J₀ n := by
  have : ∀ i : others h, SigmaFinite (laws w cal A v L a₀.F i.val) :=
    fun i => have := finite info.ready off L i; by infer_instance
  rw [←marginal h q _ (U.indicator fun _ => 1)]
  let E₀ := join h q ⁻¹' U
  have eq : (fun g => U.indicator (fun _ => (1:ℝ≥0∞)) (join h q g)) =
      E₀.indicator (fun _ => 1) := by
    funext g
    simp only [Set.indicator,E₀,mem_preimage]
  rw [eq]
  exact fixed off sz info e (B:=fun g => join h q g ∈ U) live E₀
    (join_m h q mu) (fun _ e => e)

end
end CoulombR12.OneChord
