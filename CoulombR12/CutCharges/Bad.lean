import CoulombR12.CutCharges.Collect
import CoulombR3.Section2.RoughBadGroups

/-! The bad-group estimate with one fixed finite constant chosen before the tree, its size, the grouping, the pin laws and the scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.CutCharges
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
open scoped RealInnerProductSpace Interval
variable {a b L δ R A q : ℝ}
set_option synthInstance.maxSize 8192

theorem bad (B : RoughSpatialField) (h0 : 0 ∈ Icc a b) (hR : 0 < R)
    (hSym : ∀ t ∈ Icc a b, ∀ z x y, ⟪B.spatial t z x,y⟫ = ⟪x,B.spatial t z y⟫)
    (hSpatialNeg : ∀ t ∈ interior (Icc a 0), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    (hSpatialPos : ∀ t ∈ interior (Icc 0 b), ∀ x,
      ContinuousAt (Function.uncurry B.spatial) (t,x))
    {M : ℝ≥0∞} (hM : 1 ≤ M) (mf : M < ⊤) (ap : 0 ≤ A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {U : SimpleGraph V} {hU : U.IsTree} [DecidableRel U.Adj] {root : V}
    {Rest : Type v} [Fintype Rest] {n : ℕ} (L : RoughCutLayout n Rest U hU root)
    (g : RoughVertexForces V a b) (z : PhasePoint)
    {G : Type} [DecidableEq G] (group : Fin (n+1) → G) (J : Finset G), 0 < J.card →
    (∀ j ∈ J, ∃ i, group i = j) →
    (∀ j ∈ J, Fintype.card {i : Fin (n+1) // group i = j} ≤ 5) →
    ∀ (ν : V → Measure RoughPin) [∀ v, IsFiniteMeasure (ν v)]
    (m₁ m₂ : Fin (n+1) → Measure R3) [∀ i, IsProbabilityMeasure (m₁ i)]
    [∀ i, IsProbabilityMeasure (m₂ i)], (∀ v, ν v univ ≤ M) →
    ∀ (δ L₀ q : ℝ), 0 < δ → δ ≤ 1 → 0 < L₀ →
    (∀ i, ν (L.index (.inl (.inl i))) ≤ ENNReal.ofReal (A*L₀^q) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₁ i).prod (roughPinVelocityLaw R)))) →
    (∀ i, ν (L.index (.inl (.inr i))) ≤ ENNReal.ofReal (A*L₀^q) •
      (((volume : Measure ℝ).restrict (Icc a b)).prod ((m₂ i).prod (roughPinVelocityLaw R)))) →
    Measure.pi ν {p | ∀ j ∈ J, p ∈ L.badGroup B g h0 z group δ j} ≤
      C ^ Fintype.card V * ENNReal.ofReal (L₀^(2*q)*δ)^J.card := by
  let k := rough_bad_cut_frame_bound B h0 hR hSym hSpatialNeg hSpatialPos
  refine ⟨base k.choose M A, base_finite k.choose_spec.1 mf A,?_⟩
  intro V fv dv U hU da root Rest fr n L g z G dg group J hj nonempty five
    ν fin m₁ m₂ law₁ law₂ masses δ L₀ q dp du lp r₁ r₂
  have bound := L.originalBadGroups_bound B g h0 z group J hj five hR hSym hSpatialNeg hSpatialPos ν
    m₁ m₂ _ _ M hM masses dp du r₁ r₂
  apply bound.trans
  apply collect k.choose M q ap lp
  choose f hf using (fun j : J => nonempty j j.property)
  have inj : Injective f := by
    intro x y h
    exact Subtype.ext ((hf x).symm.trans ((congrArg group h).trans (hf y)))
  have a := Fintype.card_le_of_injective (fun j : J => L.index (.inl (.inl (f j))))
    (fun _ _ h => inj (Sum.inl.inj (Sum.inl.inj (L.index.injective h))))
  simpa using a

end
end CoulombR12.CutCharges
