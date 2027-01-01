import CoulombR12.ArmsDetails.Cauchy

/-! Common-time visits and endpoint kernels evaluated on a genuinely free phase. Both are measurable over the full phase space, for arbitrary fixed measurable outer paths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

def W (J : Set ℝ) (C p q : ℝ) (X Y : ℝ → PhasePoint) :=
  WTest J C p q (fun t => (X t).1) (fun t => (X t).2)
    (fun t => (Y t).1) (fun t => (Y t).2)

lemma swap : W J C p q X Y = W J C p q Y X := WTest_comm ..

lemma symmetric : peak J b δ X Y = peak J b δ Y X := BTest_comm ..

lemma box_meas (B : ExtendedBackground) (L : RoughSpatialField) (J : Set ℝ)
    (C p q : ℝ) (m : Measurable X) :
    Measurable fun z => W J C p q X (path B L z) := by
  have joint : Measurable (fun y : PhasePoint × ℝ =>
      WIntegrand C p q (fun t => (X t).1) (fun t => (X t).2)
        (fun t => (move B L t y.1).1) (fun t => (move B L t y.1).2) y.2) := by
    have g := (move_m B L).comp
      (show Measurable fun y : PhasePoint × ℝ => (y.2,y.1) from measurable_snd.prodMk measurable_fst)
    have e : MeasurableSet {y : PhasePoint × ℝ |
        ‖(X y.2).1 - (move B L y.2 y.1).1‖ ≤ C * p ∧
        ‖(X y.2).2 - (move B L y.2 y.1).2‖ ≤ C * q} :=
      (measurableSet_le ((m.fst.comp measurable_snd).sub g.fst).norm measurable_const).inter
        (measurableSet_le ((m.snd.comp measurable_snd).sub g.snd).norm measurable_const)
    exact measurable_const.ite e measurable_const
  exact joint.lintegral_prod_right'

lemma peak_meas (B : ExtendedBackground) (L : RoughSpatialField) (J : Set ℝ)
    (b δ : ℝ) (m : Measurable X) :
    Measurable fun z => peak J b δ (path B L z) X := by
  have joint : Measurable (fun y : PhasePoint × ℝ =>
      BIntegrand δ (fun t => (move B L t y.1).1) (fun t => (X t).1) y.2) := by
    have g := (move_m B L).comp
      (show Measurable fun y : PhasePoint × ℝ => (y.2,y.1) from measurable_snd.prodMk measurable_fst)
    exact ENNReal.measurable_ofReal.comp
      (((measurable_const.add (g.fst.sub (m.fst.comp measurable_snd)).norm).pow_const 2).inv)
  exact measurable_const.mul joint.lintegral_prod_right'

end
end CoulombR12.ArmsDetails
