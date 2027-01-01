import CoulombR12.SeparationDetails.Version

/-! The two-position law has a bounded density, including push-forwards of restricted Lebesgue measure in either time order. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SeparationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped Interval
variable {T a b u s t C : ℝ} {P : Density T} {v : R3} {μ : Measure PhasePoint}
  {force : ℝ → R3}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

def positions (P : Density T) (hu : u ∈ Icc a b) (i : IntegrableOn force (Icc a b))
    (s t : ℝ) (z : PhasePoint) : PhasePoint :=
  let φ := ((Window.canonical P).flow hu i).atPhase
  ((φ z s).1,(φ z t).1)

theorem two_time (P : Density T) (hu : u ∈ Icc a b) (i : IntegrableOn force (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (ne : t ≠ s)
    (short : |t-s| ≤ Local.localTime P.M)
    (hc : 0 ≤ C) (h : μ ≤ ENNReal.ofReal C • volume) :
    LawBound (μ.map (positions P hu i s t)) (C*(15/14:ℝ)^3*|t-s|⁻¹^3) := by
  have m : Measurable (positions P hu i s t) :=
    ((Window.canonical P).flow_measurable hu hs i).fst.prodMk
      ((Window.canonical P).flow_measurable hu ht i).fst
  refine version (by positivity) (Measure.le_iff.mpr (fun U u₀ => ?_))
  let g := U.indicator (1 : PhasePoint → ℝ≥0∞)
  have mg : Measurable g := measurable_one.indicator u₀
  have k := Local.two_time_lintegral_le P hu hs ht ne short i h hc mg
  have eq : C*((14/15:ℝ)*|t-s|)⁻¹ ^ 3 = C*(15/14:ℝ)^3*|t-s|⁻¹^3 := by
    rw [mul_inv_rev,mul_pow,inv_div]
    ring
  rw [smul_apply,smul_eq_mul,←eq,← lintegral_indicator_one (μ:=μ.map _) u₀,
    lintegral_map mg m,← lintegral_indicator_one (μ:=volume) u₀,
    Measure.volume_eq_prod,lintegral_prod g mg.aemeasurable]
  exact k

theorem restricted_two_time (P : Density T) (hu : u ∈ Icc a b)
    (i : IntegrableOn force (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (ne : t ≠ s) (short : |t-s| ≤ Local.localTime P.M) (U : Set PhasePoint) :
    LawBound ((volume.restrict U).map (positions P hu i s t)) ((15/14:ℝ)^3*|t-s|⁻¹^3) := by
  simpa only [one_mul] using two_time P hu i hs ht ne short zero_le_one (restricted U)

end
end CoulombR12.SeparationDetails
