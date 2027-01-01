import CoulombR12.SelectedPins.Marginal

/-! Apply the density estimate after orienting each ordinary edge. No measurable choice of histories is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SelectedPins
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

lemma sign (cal : Calibration F.base) (A : Graph.Settings) (L : Volume.Shell a₀.q)
    (v : ℝ) (h : Anchor.Mount a₀) (x : a₀.J.verts) :
    let μ := laws w cal A v L a₀.F (h.idx x).val
    MeasurePreserving (signed h x) μ μ :=
  RepeatVolume.preserves a₀ (h.idx x).val x.val cal A v L

lemma active (m : h.free x₀) :
    (h.idx x₀).val ∈ internal a₀ \ {h.slot.val} :=
  Finset.mem_sdiff.mpr ⟨mem _,by simpa using idx_ne m⟩

include r₀ off len in
lemma density (L : Volume.Shell a₀.q) (m : h.free x₀) :
    let μ := laws w cal A v L a₀.F (h.idx x₀).val
    ∃ ρ : Measure R3, IsProbabilityMeasure ρ ∧
      μ ≤ RepeatMeasure.logFactor F w A n • FreePin.ref a σ (Volume.extent w F.base) ρ := by
  obtain ⟨t,p⟩ := off _ (mem _) (idx_ne m)
  dsimp only
  rw [Volume.price_eq _ _ _ _ _ _ _ p,ite_eq_right t,one_smul]
  subst a
  exact (r₀.fees.control a₀.q ((Volume.top_pos w).le.trans r₀.lo) r₀.hi _).dom

include r₀ off len pn in
theorem price_one (L : Volume.Shell a₀.q) (m₀ : h.free x₀)
    (p : Triangle.Affordable F w cal A D₁ n)
    (i j o : Fin n) (E : Set RoughPin)
    (f : (signed h x₀ '' E) → GroupSystem n)
    (data : ∀ e, Triangle.Trace chk w cal χ m i j o (f e) e.val)
    (same : ∀ e e', Triangle.common (f e) (f e') j o) :
    laws w cal A v L a₀.F (h.idx x₀).val E ≤ power n (-Initial.ud) := by
  let U := signed h x₀ '' E
  refine (measure_mono (subset_preimage_image (signed h x₀) E)).trans
    (((sign cal A L v h x₀).measure_preimage_le U).trans ?_)
  obtain ⟨μ,iμ,u⟩ := density r₀ len off L m₀
  refine (u U).trans ?_
  rw [smul_apply,smul_eq_mul]
  exact (mul_le_mul_right (Triangle.measure (μ:=μ) pn f data same
    (Volume.extent_pos w F.base)) _).trans p

include r₀ off len pn in
theorem price_two (L : Volume.Shell a₀.q) (m₀ : h.free x₀) (m₁ : h.free y₀)
    (p : DoubleLaunch.Affordable F w cal A n) (line : Bool)
    (i j z o : Fin n) (E : Set (RoughPin × RoughPin))
    (f : (Prod.map (signed h x₀) (signed h y₀) '' E) → GroupSystem n)
    (data : ∀ e, DoubleLaunch.Trace line w cal χ i j z o (f e) e.val.1 e.val.2)
    (same : ∀ e e', Triangle.common (f e) (f e') z o) :
    ((laws w cal A v L a₀.F (h.idx x₀).val).prod
      (laws w cal A v L a₀.F (h.idx y₀).val)) E ≤ power n (-Initial.ud) := by
  let P := Prod.map (signed h x₀) (signed h y₀)
  let U := P '' E
  have s := (sign cal A L v h x₀).prod (sign cal A L v h y₀)
  refine (measure_mono (subset_preimage_image P E)).trans ((s.measure_preimage_le U).trans ?_)
  obtain ⟨μ,iμ,u⟩ := density r₀ len off L m₀
  obtain ⟨ν,iν,v₀⟩ := density r₀ len off L m₁
  obtain ⟨t,K,hK,cK⟩ := p
  have rp := Volume.extent_pos w F.base
  have := Route.ref_finite rp a σ μ
  have := Route.ref_finite rp a σ ν
  exact (Route.dominated u v₀ U).trans ((mul_le_mul_right
    (DoubleLaunch.measure (μ:=μ) (ν:=ν) pn f data same rp hK t) _).trans cK)

end
end CoulombR12.SelectedPins
