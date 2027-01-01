import CoulombR12.CutCharges.Coefficient

/-! The good cut on the actual forced path pushes the pair of velocities to time-zero phase volume with the three stated losses. -/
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

theorem good
    {B : RoughSpatialField} {a b : ℝ} (C : RoughActualCut B a b) {t : ℝ}
    (ht : t ∈ Icc a b) (h0 : 0 ∈ Icc a b)
    (hSym : ∀ r ∈ Icc a b, ∀ z x y, ⟪B.spatial r z x, y⟫ = ⟪x, B.spatial r z y⟫)
    {δ R : ℝ} (A L₀ q : ℝ) (lp : 0 < L₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    {S : Set PhasePoint} (hS : MeasurableSet S)
    (hvel : ∀ w ∈ S, δ ≤ ‖w.1‖ ∧ δ ≤ ‖w.2‖ ∧ ‖w.1‖ ≤ R)
    (hExp : ∀ w ∈ S, ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ (fun u => (C.parent u t).1) w.1 v‖) :
    let G := Real.exp (max 1 B.lip * (b - a))
    let L := B.remainder * (b - a) * Real.exp (3 * max 1 B.lip * (b - a)) * (G ^ 2 + G)
    let K := cubes R L * A^2
    let μ := Measure.map (C.cut ht) ((volume.restrict S).withDensity
      (fun x => ENNReal.ofReal (factor A L₀ q * ‖x.1‖⁻¹ * ‖x.2‖⁻¹)))
    μ ≤ ENNReal.ofReal (K * L₀^(2*q)*δ^(-3:ℝ)*δ^(-3:ℝ)*δ^(-2:ℝ)) • volume ∧
    K * L₀^(2*q)*δ^(-3:ℝ)*δ^(-3:ℝ)*δ^(-2:ℝ) = K * L₀^(2*q)*δ^(-8:ℝ) ∧
    μ ≤ ENNReal.ofReal (K * L₀^(2*q)*δ^(-8:ℝ)) • volume := by
  intro G L K μ
  have bound := C.cut_good_density_bounded ht h0 hSym hδ hδ1
    (show 0 ≤ factor A L₀ q from sq_nonneg _) hR hS hvel hExp
  obtain ⟨p,r⟩ := coefficient (cubes R L) A L₀ q lp hδ
  refine ⟨?_,r,?_⟩
  · unfold K
    rw [←p]
    exact bound
  · unfold K
    rw [←r,←p]
    exact bound

end
end CoulombR12.CutCharges
