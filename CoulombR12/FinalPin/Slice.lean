import CoulombR12.FinalPin.Shadow

/-! Hold the last mark until after the other conditional integrals. The joint image can be nonmeasurable. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FinalPin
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
variable {γ : Orientation a₀.q} {S : Finset (Ed a₀.q)} {p : PhasePoint}
    {g₁ g₂ : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (step : Opened a₀ γ root S j)
    (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
    (d₂ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L v₂ y₂ Q hn hc')
    (fr : Frozen a₀ S v₁ v₂ y₁ y₂)
    (width : 2 ≤ C₀) (h₁ : p ∈ closedBall (history P 0 root) (boxScaleP0 n v))
    (h₂ : p ∈ closedBall (history Q 0 root) (boxScaleP0 n v))
open scoped CoulombR12.Volume
open Volume (laws)
variable (hr : root ∈ a₀.J.verts) {E : Set PhasePoint} {g : Ed a₀.q → RoughPin}
    {Y : ℝ≥0∞} {f : (Ed a₀.q → RoughPin) → ℝ≥0∞}
open FirstEquality (power power_plus power_le)
open Seeds (internal Inner read)
variable {η : ℝ} (price : FullMark.Prices F w cal A M C₀ v η n J₁)

variable {U : Set (PhasePoint × Inner (internal a₀))}
    (m : MeasurableSet U) (mark : j ∈ marks a₀)
    (live : ∀ p g z, z ∈ sectionOf (internal a₀) U p g →
      Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L (a₀.turn.father j) p g z)

def tailFee (a₀ : Specification.Route w H) (j : Ed a₀.q) (A : Graph.Settings) (v : ℝ) :=
  Interior.size (Cuts.diameter A n v 1) * Measured.saving n ^ ((marks a₀).erase j).card

include r₀ pr width m mark live

lemma slice (g : Ed a₀.q → RoughPin) {R : Set (PhasePoint × RoughPin)}
    (mr : MeasurableSet R) (sub : joint a₀ j U g ⊆ R) (p : PhasePoint) :
    lmarginal (laws w cal A v L a₀.F) (marks a₀)
      (fun g => volume (sectionOf (internal a₀) U p g)) g ≤
        tailFee a₀ j A v * laws w cal A v L a₀.F j (Prod.mk p ⁻¹' R) := by
  let r := Prod.mk p ⁻¹' R
  have h := mr.preimage (show Measurable (Prod.mk p : RoughPin → PhasePoint × RoughPin)
    from measurable_const.prodMk measurable_id)
  rw [← Finset.insert_erase mark,lmarginal_insert _ (measurable_slice m p)
    (Finset.notMem_erase _ _),← lintegral_indicator_const h]
  apply lintegral_mono
  intro t
  have hr := (ends a₀.turn (Finset.mem_filter.mp mark).1).2
  let Y := r.indicator (fun _ => Interior.size (Cuts.diameter A n v 1)) t
  have e : r.indicator (fun _ => tailFee a₀ j A v) t =
      Y * Measured.saving n ^ ((marks a₀).erase j).card := by
    by_cases a : t ∈ r <;> simp only [Y,a,indicator_of_mem,indicator_of_notMem,tailFee,zero_mul,
      not_false_eq_true]
  apply le_trans _ e.symm.le
  refine others (p:=p) (β:=β) (o:=o) r₀ pr width hr (Finset.erase_subset _ _)
    (measurable_slice m p) ?_
  intro q he nz
  obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero nz
  have a : t ∈ r := by
    apply sub
    refine ⟨q,z,?_,hz,?_⟩
    · intro i hi
      have d : i ≠ j := by rintro rfl; exact hi mark
      rw [he i (fun m => hi (Finset.mem_erase.mp m).2),update_of_ne d]
    rw [he j (Finset.notMem_erase _ _),update_self]
  refine ⟨⟨z,live p q z hz⟩,?_⟩
  rw [show Y = Interior.size (Cuts.diameter A n v 1) from indicator_of_mem a _]
  exact fibre r₀ pr width hr (live p q)

lemma project_two (g : Ed a₀.q → RoughPin) :
    lmarginal (laws w cal A v L a₀.F) (marks a₀) (value (internal a₀) U) g ≤
      tailFee a₀ j A v * (volume.prod (laws w cal A v L a₀.F j)) (joint a₀ j U g) := by
  let ν := (volume : Measure PhasePoint).prod (laws w cal A v L a₀.F j)
  let R := toMeasurable ν (joint a₀ j U g)
  have mr : MeasurableSet R := measurableSet_toMeasurable ..
  rw [Interior.commute m,←measure_toMeasurable (μ:=ν) (joint a₀ j U g),
    Measure.prod_apply mr,←lintegral_const_mul _ (measurable_measure_prodMk_left mr)]
  exact lintegral_mono (slice r₀ pr width m mark live g mr (subset_toMeasurable ..))

end
end CoulombR12.FinalPin
