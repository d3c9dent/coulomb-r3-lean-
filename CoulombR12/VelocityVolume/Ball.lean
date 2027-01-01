import CoulombR12.VelocityPath.Velocity

/-! The two-dimensional gain for a velocity fibre under either of the two ordinary pin laws. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityVolume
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

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts) (last : Last a₀ x y z j l)
    (small : boxScaleP0 n v ≤ r) (off : marks a₀ = ∅)


section
variable {T a₁ C₁ D₁ Q₁ : ℝ} {μ : Measure RoughPin} {f : RoughPin → ℝ≥0∞}

def charge (a T D r : ℝ) :=
  ENNReal.ofReal D * ENNReal.ofReal (T - -a) * ENNReal.ofReal (257 * unitBallVolumeR3 * r^2)

lemma slice (rp : 0 < r) (cp : 0 < C) (ctrl : TreeVolume.Control a₁ T C C₁ D₁ μ)
    (m : Measurable f) (ub : ∀ u, f u ≤ Y)
    (close : ∀ u t : RoughPin, f u ≠ 0 → f t ≠ 0 → u.1 = t.1 → dist u.2.2 t.2.2 ≤ r) :
    ∫⁻ u, f u ∂μ ≤ Y * charge a₁ T D₁ r := by
  let E := {u | f u ≠ 0}
  have me : MeasurableSet E := (measurableSet_eq_fun m measurable_const).compl
  obtain ⟨m₀,b,p⟩ := ctrl.dom
  refine le_trans (lintegral_mono (g:=E.indicator fun _ => Y) ?_) ?_
  · intro u
    by_cases h : u ∈ E
    · rw [indicator_of_mem h];exact ub u
    rw [indicator_of_notMem h,show f u = 0 from not_ne_iff.mp h]
  rw [lintegral_indicator_const me]
  refine mul_le_mul_right (rough_ordinary_pin_fiber cp μ m₀ p me ?_) _
  intro t ht x
  rcases ({u : R3 | (t,x,u) ∈ E}).eq_empty_or_nonempty with e|⟨v,hv⟩
  · rw [e,measure_empty];exact bot_le
  refine (measure_mono ?_).trans (roughPinVelocityLaw_ball C v rp)
  intro u hu
  exact mem_closedBall.mpr (close (t,x,u) (t,x,v) hu hv rfl)

end

end
end CoulombR12.VelocityVolume
