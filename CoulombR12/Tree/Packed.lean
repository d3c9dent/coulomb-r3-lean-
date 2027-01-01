import CoulombR12.Tree.Several

/-! Short-path estimates are needed only on compact subsets. Each chord may use a different necessary comparison when projecting the same event. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Tree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option maxHeartbeats 4900000 in
theorem packed {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} {B : RoughSpatialField}
    (reg : Regular B a T) (hR : 0 < R) (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q)
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) :
    let h0 := reg.origin
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A₀ * Real.log N ^ q
    ∀ {X : Type v} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ : X) (P : SimpleGraph X) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ chords : Finset (Sym2 X), (∀ e ∈ chords, IsPresentChord Dtree htree P e) →
    packK (2*r) M₀ ≤ chords.card →
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal M) →
    (∀ x (hx : 0 < Dtree.dist root₀ x), ¬ H.Adj (treeParent Dtree htree root₀ x hx) x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc (-a) T)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, (p x).1 ∈ Icc (-a) T ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc (-a) T) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∀ x y, s(x,y) ∈ chords → ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y x t').1 - (Y y t').1‖ ≤ η) →
    (∀ e ∈ chords, chordCycleLen Dtree e ≤ 300 →
      ∀ S ⊆ E, IsCompact S → Sections Dtree htree root₀ ν S e (ENNReal.ofReal (N ^ (-reserve)))) →
    let n := Fintype.card X
    Measure.pi ν E ≤ (4 * ENNReal.ofReal M ^ 3)^n *
      ENNReal.ofReal (N ^ (-reserve * r)) := by
  classical
  intro h0
  filter_upwards [many.{v} hm reg hR hC hA hq hQ hQfin] with N pay
  intro δ η D X _ _ Dt ht _ rt P r m₀ hr fan chords hc hk H matchH F hi hf g z ν _ m _ hν hdom
    E hE hsup hdyn htest n
  have : IsFiniteMeasure (Measure.pi ν) := by infer_instance
  have : BorelSpace (X → RoughPin) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace (X → RoughPin) := by infer_instance
  have : SigmaCompactSpace (X → RoughPin) := by infer_instance
  rw [hE.measure_eq_iSup_isCompact]
  refine iSup_le fun S => iSup_le fun s => iSup_le fun b => ?_
  have ms := b.isClosed.measurableSet
  refine pay Dt ht rt P hr fan chords hc hk H matchH F hi hf z ν m hν hdom S ms
    (fun p h => hsup p (s h)) (fun p h => hdyn p (s h)) ?_
  intro L _ len mem order
  have sub : (L.take r).Sublist L := List.take_sublist ..
  exact ⟨L.take r,by rw [List.length_take,len,min_eq_left (by omega)],order.sublist sub,
    fun e he => htest e (mem e (sub.subset he)).1 (mem e (sub.subset he)).2 S s b⟩

end
end CoulombR12.Tree
