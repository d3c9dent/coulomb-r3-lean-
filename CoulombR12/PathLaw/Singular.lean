import CoulombR12.PathLaw.Trace

/-! The one-label path laws are mutually singular at every positive duration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Particles
open CoulombR3.Section4.Main (iid SolvesA acceleration motion reference)
open CoulombR3.Section4.Marginal (tv gaps tv_one paths paths_m)
open scoped Interval
variable {n k : ℕ} {T : ℝ} {P : Density T} {Φ : ℝ → PhasePoint → PhasePoint}
    {i j : Fin n} {x y : State n} {f₀ : PhasePoint → ℝ}
open CoulombR3.Section3.Orbit (Seg Path run)
open CoulombR3.Section4.Main (field solvesA)
open CoulombR3.Section4.Marginal (gap_le)

theorem reference_full (I : C11.Datum) (hΦ : Continuous (uncurry Φ)) (tp : 0 < T)
    (dyn : Main.Dynamics I.p P Φ) :
    (phaseDensity I.p).map (reference hΦ T) (follows hΦ tp) = 1 := by
  let _ := I.prob
  rw [Measure.map_apply (ref_m hΦ T) (follows_m hΦ tp)]
  have u : reference hΦ T ⁻¹' follows hΦ tp = univ := by
    apply eq_univ_of_forall
    intro z
    change reference hΦ T z = reference hΦ T (Φ 0 z)
    rw [dyn.start]
  rw [u,measure_univ]

/-- This is the total variation of the one-label laws on the full space
of continuous paths, as opposed to that of the time marginals. -/
theorem one_label (I : C11.Datum) (hΦ : Continuous (uncurry Φ)) (tp : 0 < T)
    (dyn : Main.Dynamics I.p P Φ) (hn : 2 ≤ n) (i : Fin n) :
    tv ((iid I.p n).map (actual T i)) ((phaseDensity I.p).map (reference hΦ T)) = 1 := by
  let _ := I.prob
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j,hj⟩ := exists_ne i
  let μ := (iid I.p n).map (actual T i)
  let ν := (phaseDensity I.p).map (reference hΦ T)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (actual_m T i).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (ref_m hΦ T).aemeasurable).mpr I.prob
  apply le_antisymm (tv_one μ ν)
  refine le_trans ?_ (gap_le μ ν (follows_m hΦ tp))
  rw [Measure.real,Measure.real,show μ _ = 0 from actual_null I hΦ tp dyn hj.symm,
    show ν _ = 1 from reference_full I hΦ tp dyn]
  norm_num

end
end CoulombR12.PathLaw
