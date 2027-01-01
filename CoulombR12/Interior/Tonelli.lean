import CoulombR12.Interior.Marked
import CoulombR12.Projection.Average

/-! Exchange the absolute phase integration with the restricted product law. -/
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

def innerLaw (ν : Ed q → Measure RoughPin) (D₀ : Finset (Ed q)) :=
  (volume : Measure PhasePoint).prod (Measure.pi fun j : D₀ => ν j)

instance finite (ν : Ed q → Measure RoughPin) [∀ i, SigmaFinite (ν i)] (D₀ : Finset (Ed q)) :
    SigmaFinite (innerLaw ν D₀) := by unfold innerLaw; infer_instance

def sectionOf (D₀ : Finset (Ed q)) (U : Set (PhasePoint × Inner D₀))
    (p : PhasePoint) (g : Ed q → RoughPin) :=
  {z | (p,read D₀ (g,z)) ∈ U}

def value (D₀ : Finset (Ed q)) (U : Set (PhasePoint × Inner D₀)) (g : Ed q → RoughPin) :=
  ∫⁻ p, volume (sectionOf D₀ U p g)

lemma measurable (m : MeasurableSet U) :
    Measurable (fun t : PhasePoint × (Ed q → RoughPin) => volume (sectionOf D₀ U t.1 t.2)) := by
  have h : MeasurableSet {t : (PhasePoint × (Ed q → RoughPin)) × PhasePoint |
      (t.1.1,read D₀ (t.1.2,t.2)) ∈ U} :=
    (measurable_fst.fst.prodMk ((read_meas _).comp (measurable_fst.snd.prodMk measurable_snd))) m
  exact measurable_measure_prodMk_left h

lemma measurable_value (m : MeasurableSet U) : Measurable (value D₀ U) :=
  (measurable m).lintegral_prod_left'

lemma integrate (ν : Ed q → Measure RoughPin) [∀ i, SigmaFinite (ν i)]
    (m : MeasurableSet U) :
    (volume.prod (innerLaw ν D₀)) U = lmarginal ν D₀ (value D₀ U) 0 := by
  have e : ∀ p (f : D₀ → RoughPin),
      volume (sectionOf D₀ U p (updateFinset 0 D₀ f)) = volume {z | (p,z,f) ∈ U} := by
    intro p f
    congr 1
    ext z
    change (p,read D₀ (extend D₀ (z,f))) ∈ U ↔ _
    rw [read_extend]
    rfl
  have m₁ := (measurable m).comp (measurable_fst.prodMk
    (measurable_updateFinset (x:=(0:Ed q → RoughPin)) (s:=D₀) |>.comp measurable_snd))
  rw [Measure.prod_apply m]
  simp_rw [innerLaw,Measure.prod_apply_symm (measurable_prodMk_left m),lmarginal,value]
  rw [lintegral_lintegral_swap (f:=fun p f => volume (sectionOf D₀ U p (updateFinset 0 D₀ f)))
    m₁.aemeasurable |>.symm]
  exact lintegral_congr fun p => lintegral_congr fun f => (e p f).symm

end
end CoulombR12.Interior
