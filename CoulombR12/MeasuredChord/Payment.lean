import CoulombR12.MeasuredChord.Located

/-! The two estimates are used with the identical compact restriction, ordinary product and anchor slot. -/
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

/-- Insert the single-chord bound in the unmarked local majorant.
The logarithmic factor is explicit and the constant precedes the dyadic speed. -/
theorem payment (F : FlowData a σ) (w : Coordinates.Range)
    (cal : Calibration F.base) (A : Graph.Settings) (J₀ : ℕ) (Z M₁ : ℝ)
    (bar : A.Tbar = a) (zn : 0 ≤ Z) (mp : 0 ≤ M₁)
    (fine : A.ψ ≤ μ₁) (wide : 2*w.p.lam ≤ μ₀) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ {X : Set (State n)} {d M ε v η D c d₁ D₁ β : ℝ} {k b m : ℕ}
      {Λ : Finset ℝ} {J₁ : Set PhasePoint} {W : Weights}
      {S : Threshold W (Initial.law F.extended)}
      {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X},
      ChordSection.Info obs cal d M ε v η μ₁ k b J₀ J₁ →
      ∀ {H : Full n} {a₀ : Specification.Route w H},
      (graphOf a₀).edgeSet.ncard ≤ J₀ →
      ∀ (h : Anchor.Mount a₀), (∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i) →
      ∀ x y, loose a₀ (x,y) → ∀ L : Volume.Shell a₀.q,
      ∀ (Q₀ : ℝ), 0 < Q₀ → ∀ (clock : (spine a₀ → RoughPin) → ℝ)
        (E : Set (Config (spine a₀) × PhasePoint)), IsCompact E →
        (∀ t z, (t,z) ∈ E → Located obs cal d M ε v η k b J₁ h x y L M₁ Q₀ clock t z) →
        AnchorVolume.Majorant (onTree a₀ (laws w cal A v L a₀.F)) E (R (2*μ₁) n) (fun _ => 1)
          (K * ENNReal.ofReal (Real.log n ^ 3) * ENNReal.ofReal (Q₀^2) * power n (-Fan.η/1000)) := by
  obtain ⟨K,k,q⟩ := AnchorVolume.ordinary (B:=F.extended) w cal A bar mp zn fine wide (J₀+1)
  refine ⟨K,k,?_⟩
  filter_upwards [q,lemma_onechord F w cal A J₀ Z M₁ zn mp fine wide] with n a' p
    X d M ε v η D c d₁ D₁ β k b m Λ J₁ W S obs info H a₀ size h plain x y chord L Q₀ qp clock E compact live
  have e := Specification.Route.inside_size size
  have : ∀ i, IsFiniteMeasure (onTree a₀ (laws w cal A v L a₀.F) i) := finite info plain L
  obtain ⟨no,free⟩ := plain _ (mem h.slot)
  have l := (Volume.top_pos w).le.trans info.ready.lo
  refine a' h.toFrame e F.field (original F) Q₀ qp a₀.q h.slot.val l info.ready.hi
    (onTree a₀ (laws w cal A v L a₀.F)) ?_ clock E compact
    (fun _ _ u => (live _ _ u).witness) _ measurable_const _ ?_
  · unfold OneChord.onTree
    rw [Volume.price_eq _ _ _ _ _ _ _ free,ite_eq_right no,one_smul]
    rfl
  exact p info size h (fun _ j _ => plain _ j) x y chord L Q₀ _ _ E compact
    (fun _ _ u => (live _ _ u).source)

end
end CoulombR12.MeasuredChord
