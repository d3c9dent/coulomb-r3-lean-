import CoulombR12.Interior.Compare

/-! Changing the root reverses some relative phases without changing their laws. -/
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

open TreeVolume (pre free rate band out start bridge bridgeReach bridgeScale)
open scoped CoulombR12.Volume

def flipPin (p : RoughPin) : RoughPin := (p.1,-p.2)

lemma flip_pre (p : RoughPin) : pre (flipPin p) = flipPin (pre p) := by
  simp [pre,flipPin,sub_eq_add_neg,add_comm]

lemma flip_free (N c R a T A : ℝ) (p : RoughPin) :
    free N c R a T A (flipPin p) = free N c R a T A p := by
  rw [free,flip_pre]
  simp [free,rate,TreeVolume.start,TreeVolume.band,out,FreePin.phase,flipPin]

lemma flip_bridge (N d R a T : ℝ) (p : RoughPin) :
    bridge N d R a T (flipPin p) = bridge N d R a T p := by
  simp [bridge,bridgeReach,bridgeScale,FreePin.box,FreePin.ball,Metric.mem_closedBall,flipPin]

theorem tariff (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (v : ℝ)
    (L : Volume.Shell q) (U : Set (Sym2 (Fin n))) (j : Ed q) (p : RoughPin) :
    Volume.tariff w cal A v L U j (flipPin p) = Volume.tariff w cal A v L U j p := by
  have h : Volume.ordinary w B A v q j (flipPin p) = Volume.ordinary w B A v q j p := by
    unfold Volume.ordinary
    split
    · exact flip_bridge ..
    exact flip_free ..
  unfold Volume.tariff
  rw [h]
  simp [Volume.packed,Volume.across,flipPin]

theorem flip_law (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (v : ℝ)
    (L : Volume.Shell q) (U : Set (Sym2 (Fin n))) (j : Ed q) :
    MeasurePreserving flipPin (Volume.laws w cal A v L U j) (Volume.laws w cal A v L U j) := by
  have m : MeasurePreserving flipPin ((Volume.clock q j).prod volume) ((Volume.clock q j).prod volume) :=
    (MeasurePreserving.id _).prod TreeVolume.neg_preserves
  refine ⟨m.measurable,?_⟩
  ext E he
  unfold Volume.laws Volume.law
  rw [Measure.map_apply m.measurable he,withDensity_apply _ (m.measurable he),
    withDensity_apply _ he,←m.setLIntegral_comp_preimage he (Volume.tariff_meas ..)]
  exact lintegral_congr fun y => (tariff _ _ _ _ _ _ _ y).symm

def switch (a₀ : Specification.Route w H) (γ : Orientation a₀.q) (j : Ed a₀.q) :=
  if γ.child j = a₀.turn.child j then (id : RoughPin → RoughPin) else flipPin

lemma preserves (a₀ : Specification.Route w H) (γ : Orientation a₀.q) (j : Ed a₀.q)
    (cal : Calibration B) (A : Graph.Settings) (v : ℝ) (L : Volume.Shell a₀.q) :
    let μ := Volume.laws w cal A v L a₀.F j
    MeasurePreserving (switch a₀ γ j) μ μ := by
  intro μ
  unfold switch
  split
  · exact MeasurePreserving.id _
  exact flip_law ..

end
end CoulombR12.Interior
