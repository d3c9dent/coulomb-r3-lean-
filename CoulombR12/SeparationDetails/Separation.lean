import CoulombR12.SeparationDetails.Joint
import CoulombR12.SeparationDetails.Cubic

/-! Lemma l:separation. Choose one short-time scale and one positive expansion constant before all trajectories, times and initial measures. -/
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

theorem lemma_separation (P : Density T) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      (∀ a b : ℝ, |b-a| ≤ δ → ∀ (y w : ℝ → R3) (A : ℝ → R3 →L[ℝ] R3) (v : R3),
        ContinuousOn y (uIcc a b) →
        (∀ t ∈ Ioo (min a b) (max a b), HasDerivAt y (w t) t) →
        AbsolutelyContinuousOnInterval w a b → y a = 0 → w a = v →
        (∀ᵐ t ∂volume.restrict (uIcc a b),
          A t ∈ closure (convexHull ℝ (range ((Window.canonical P).spatial t))) ∧
          HasDerivAt w (A t (y t)) t) →
        c * |b-a| * ‖v‖ ≤ ‖y b‖ ∧ ‖y b - (b-a) • v‖ ≤ P.M * |b-a|^3 * ‖v‖) ∧
      (∀ (a b u s t : ℝ) (hu : u ∈ Icc a b) (force : ℝ → R3) (i : IntegrableOn force (Icc a b)),
        s ∈ Icc a b → t ∈ Icc a b → t ≠ s → |t-s| ≤ δ →
        ∀ (C : ℝ) (μ : Measure PhasePoint), 0 ≤ C → μ ≤ ENNReal.ofReal C • volume →
          LawBound (μ.map (positions P hu i s t)) (C*c⁻¹^3*|t-s|⁻¹^3)) := by
  refine ⟨Local.localTime P.M,14/15,Local.localTime_pos P.m_nonneg,by norm_num,?_,?_⟩
  · intro a b h y w A v hc hd hw h0 hv ha
    exact ⟨Detail.lemma_separation P h hc hd hw h0 hv ha,error P h hc hd hw h0 hv ha⟩
  · intro a b u s t hu force i hs ht ne short C μ hn h
    rw [inv_div]
    exact two_time P hu i hs ht ne short hn h

end
end CoulombR12.SeparationDetails
