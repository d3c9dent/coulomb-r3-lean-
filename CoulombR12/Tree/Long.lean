import CoulombR12.Tree.Field

/-! Proposition p:rough for a single chord with eight exterior edges. All fixed pins remain unchanged and every vertex is recomputed with its actual incident force. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12.Tree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem one_long {M : ℝ} (hm : 1 ≤ M) {a T R C A₀ q : ℝ} {B : RoughSpatialField}
    (reg : Regular B a T) (hR : 0 < R) (hC : 0 < C) (hA : 1 ≤ A₀) (hq : 0 ≤ q)
    {Q : Set PhasePoint} (hQ : MeasurableSet Q) (hQfin : (volume : Measure PhasePoint) Q < ⊤) :
    let h0 := reg.origin
    ∀ᶠ N : ℝ in atTop,
    let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let D := A₀ * Real.log N ^ q
    ∀ {X : Type v} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ l r : X),
    ∀ (free : X → Prop) [DecidablePred free] (fixed : {x // ¬ free x} → RoughPin),
    (∀ x, ¬ free x → ∀ y ∈ (treePath Dtree htree root₀ x).support, ¬ free y) →
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (ν : X → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
      (m : X → Measure R3) [∀ x, IsProbabilityMeasure (m x)],
    (∀ x, ν x univ ≤ ENNReal.ofReal M) →
    (∀ x (hx : 0 < Dtree.dist root₀ x), ¬ H.Adj (treeParent Dtree htree root₀ x hx) x → free x →
      ν x ≤ ENNReal.ofReal D •
        (((volume : Measure ℝ).restrict (Icc (-a) T)).prod ((m x).prod (roughPinVelocityLaw R)))) →
    ∀ E : Set (X → RoughPin), MeasurableSet E →
    (∀ p ∈ E, ∀ x, free x → (p x).1 ∈ Icc (-a) T ∧ ‖(p x).2.2‖ ≤ R ∧
      (roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x ∈ Q) →
    (∀ p ∈ E,
      let Y := fun x (t : Icc (-a) T) => B.transport ((g p).integrable x) ⟨0,h0⟩
        ((roughArrayForest Dtree htree root₀ (g p) h0 ∅ p).vertexPhase B h0 (fun _ => z) x) t
      (∀ x t, ‖(Y x t).2‖ ≤ C) ∧
      ∃ t : Icc 0 T,
        let t' : Icc (-a) T := ⟨t,h0.1.trans t.property.1,t.property.2⟩
        ‖(Y l t').1 - (Y r t').1‖ ≤ η) →
    8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) →
    let J := ENNReal.ofReal M ^ Fintype.card X
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      2 * ENNReal.ofReal (N ^ (-reserve)) * J * J * J * J := by
  intro h0
  filter_upwards [rough_lift_long.{v} B h0 le_rfl h0.2 hR hC hA hq reg.sym reg.neg reg.pos hQ hQfin,
    eventually_ge_atTop (1:ℝ)] with N pack hN
  intro δ η D X _ _ Dt ht _ rt l r free _ fixed closed H matchH F hi hf g z ν _ m _ hν hdom
    E hE hsup hdyn count J
  obtain ⟨hforce,_,_⟩ := roughIncident_inputs Dt ht rt H F hi hf
  let κ (x : X) := if h : free x then ν x else Measure.dirac (fixed ⟨x,h⟩)
  have : ∀ x, IsFiniteMeasure (κ x) := fun x => by unfold κ; split <;> infer_instance
  have hM := ENNReal.one_le_ofReal.mpr hm
  have mass (x : X) : κ x univ ≤ ENNReal.ofReal M := by
    unfold κ
    split
    · exact hν x
    · simpa using hM
  rw [← roughPi_apply_fixed ν free fixed hE]
  change Measure.pi κ E ≤ _
  refine le_trans (pack Dt ht rt l r H matchH g z κ free closed count m
      (fun x hx g hf => by simpa only [κ,dite_eq_left hf] using hdom x hx g hf)
      hforce _ hM mass E hE hsup hdyn) ?_
  have sub : ENNReal.ofReal (N ^ (-roughD0)) ≤ ENNReal.ofReal (N ^ (-reserve)) := by
    simpa only [mul_one] using weaker hN zero_le_one
  change 2 * ENNReal.ofReal (N ^ (-roughD0)) * J * J * J * J ≤ _
  gcongr

end
end CoulombR12.Tree
