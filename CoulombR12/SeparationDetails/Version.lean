import CoulombR12.Detail.Separation

/-! Represent a dominated phase law by a measurable real density bounded at every point. No total mass restriction. -/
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

def LawBound (μ : Measure PhasePoint) (C : ℝ) : Prop :=
  ∃ f : PhasePoint → ℝ, Measurable f ∧ μ = phaseDensity f ∧ ∀ z, f z ∈ Icc 0 C

theorem version (hc : 0 ≤ C) (h : μ ≤ ENNReal.ofReal C • volume) : LawBound μ C := by
  let ν : Measure PhasePoint := volume.withDensity (fun _ => ENNReal.ofReal C)
  have l : μ ≤ ν := by simpa [ν,withDensity_const] using h
  let _ : SigmaFinite ν := SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let _ : SigmaFinite μ := Measure.sigmaFinite_of_le ν l
  let g := fun z => min (μ.rnDeriv ν z) 1
  have mg : Measurable g := (Measure.measurable_rnDeriv μ ν).min measurable_const
  have eq : g =ᵐ[ν] μ.rnDeriv ν := by
    filter_upwards [Measure.rnDeriv_le_one_of_le l] with z hz
    exact min_eq_left hz
  have law : μ = ν.withDensity g := ((withDensity_congr_ae eq).trans
    (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le l))).symm
  let d := fun z => ENNReal.ofReal C * g z
  have b (z) : d z ≤ ENNReal.ofReal C := (mul_le_mul_right (min_le_right _ _)
    (ENNReal.ofReal C)).trans_eq (mul_one _)
  refine ⟨fun z => (d z).toReal,(measurable_const.mul mg).ennreal_toReal,?_,fun z =>
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.ofReal_ne_top (b z)).trans_eq
      (ENNReal.toReal_ofReal hc)⟩⟩
  have e : (fun z => ENNReal.ofReal ((d z).toReal)) = d :=
    funext fun z => ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b z))
  rw [phaseDensity,e]
  exact law.trans (withDensity_mul volume (f:=fun _ => ENNReal.ofReal C) measurable_const mg).symm

theorem restricted (U : Set PhasePoint) : volume.restrict U ≤ ENNReal.ofReal 1 • volume := by
  simpa using (Measure.restrict_le_self (μ:=(volume : Measure PhasePoint)) (s:=U))

end
end CoulombR12.SeparationDetails
