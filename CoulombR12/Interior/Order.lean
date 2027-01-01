import CoulombR12.Interior.Tonelli

/-! Fix the ordinary pins before integrating the new phase and the marked measurements. -/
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

open Seeds (Inner read read_meas extend read_extend)
variable {D₀ : Finset (Ed q)} {ν : Ed q → Measure RoughPin} [∀ i, SigmaFinite (ν i)]
    {U : Set (PhasePoint × Inner D₀)} {Y : ℝ≥0∞}
    {g : Ed q → RoughPin} {p : PhasePoint}

theorem commute (m : MeasurableSet U) (S : Finset (Ed q)) :
    lmarginal ν S (value D₀ U) g =
      ∫⁻ p, lmarginal ν S (fun g => volume (sectionOf D₀ U p g)) g := by
  have m₁ := (measurable m).comp (measurable_fst.prodMk
    (measurable_updateFinset (x:=g) (s:=S) |>.comp measurable_snd))
  unfold value lmarginal
  exact (lintegral_lintegral_swap (f:=fun p f => volume (sectionOf D₀ U p (updateFinset g S f)))
    m₁.aemeasurable).symm

lemma measurable_slice (m : MeasurableSet U) (p : PhasePoint) :
    Measurable (fun g => volume (sectionOf D₀ U p g)) :=
  (measurable m).comp (measurable_const.prodMk measurable_id)

lemma bound (m : MeasurableSet U) (S : Finset (Ed q)) {R : Set PhasePoint}
    (mR : MeasurableSet R) (l : ∀ p, lmarginal ν S
       (fun g => volume (sectionOf D₀ U p g)) g ≤ R.indicator (fun _ => Y) p) :
    lmarginal ν S (value D₀ U) g ≤ Y * volume R := by
  rw [commute m,←lintegral_indicator_const mR]
  exact lintegral_mono l

end
end CoulombR12.Interior
