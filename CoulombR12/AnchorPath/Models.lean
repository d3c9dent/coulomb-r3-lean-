import CoulombR12.AnchorPath.Travel

/-! Each free or isolated vertex admits a single parent trajectory on the full interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorPath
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
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (Light)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here spanR)
open Restoration (single one_cont)
open scoped Interval
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {s₀ t₀ u r D₁ C₁ Y B₁ : ℝ} {I₀ : Full n} {e : LocalEdge P}
    {B : VlasovBackground}

variable (m : Light F w A χ P)
    (bd : Binned.Bound F w A P)

include m bd hn in
lemma start (i : Fin n) : ‖P.v i 0‖ ≤ spanR F.base w.β := by
  have g := VelocityPath.bounded bd hn i (show (0:ℝ) ∈ Icc 0 P.t₁ from ⟨le_rfl,m.actual.ph.nn⟩)
  rw [Prod.norm_def] at g
  exact (max_le_iff.mp g).2

include m in
lemma pay {S : Finset (Fin n)} (un : untouched w F.base A.A χ P i S)
    (no : i ∉ S) (one : S.card ≤ 1) (ht : t ∈ Icc 0 P.t₁) :
    ‖Restore.unpaid F.base P i t - (∑ j ∈ S, ∫ s in (0:ℝ)..t, single P i j s)‖ ≤
    chart w * boxScaleP0 n χ := by
  rw [Restore.from_zero m.actual no ht]
  refine (Restore.oneward m.actual m.trace no un m.beta m.one ht).trans ?_
  unfold restFee chart
  have a : (S.card:ℝ) ≤ 1 := by exact_mod_cast one
  exact mul_le_mul (by linarith only [a]) (ChordFlight.widen m.one (w.hβ.le.trans m.beta))
    (by unfold Restoration.R; positivity) (by positivity)

include m bd hn in
lemma tracked (un : untouched w F.base A.A χ P i ∅) : Track w cal χ P i := by
  refine travel m.actual (start (hn:=hn) m bd i) (fun _ => 0) continuousOn_const ?_ ?_
  · simp [(Centres.kick_pos cal).le]
  intro t ht
  simpa using pay m un (by simp) (by simp) ht

include m bd hn in
lemma tracked_pair (ne : i ≠ l) (u : untouched w F.base A.A χ P i {l}) (p : Pair cal P i l Y) :
    Track w cal χ P i := by
  refine travel m.actual (start (hn:=hn) m bd i) (single P i l)
    (one_cont m.actual.ph _ _) p.impulse ?_
  intro t ht
  simpa using pay m u (by simpa using ne) (by simp) ht

end
end CoulombR12.AnchorPath
