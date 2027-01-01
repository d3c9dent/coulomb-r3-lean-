import CoulombR12.PathLaw.Atom

/-! Disintegrate the full product at a single label. -/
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

/-- Conditional on all phases except j, prescribing the acceleration at i
is a null event. The section need not select a measurable position. -/
lemma prescribed [IsProbabilityMeasure (phaseDensity f₀)] (ne : i ≠ j)
    (g : PhasePoint → R3) (E : Set (State n)) (m : MeasurableSet E)
    (a : ∀ x ∈ E, acceleration x i = g (x i)) : iid f₀ n E = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhasePoint) j
    have h := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => phaseDensity f₀) j).symm e
    have hmap : ((phaseDensity f₀).prod (iid f₀ n)).map e.symm = iid f₀ (n+1) := h.map_eq
    rw [← hmap,Measure.map_apply e.symm.measurable m,
      Measure.prod_apply_symm (e.symm.measurable m)]
    refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero_fun
    filter_upwards with y
    apply slice_null
    intro z hz w hw
    let u := e.symm (z,y)
    let v := e.symm (w,y)
    have su : u ∈ E := hz
    have sv : v ∈ E := hw
    have same : ∀ l, l ≠ j → u l = v l := by
      refine j.forall_iff_succAbove.mpr ⟨fun h => False.elim (h rfl),?_⟩
      intro l _
      simp [u,v,e]
    have q := unique_position ne same (by rw [a u su,a v sv,same i ne])
    simpa [u,v,e] using q

end
end CoulombR12.PathLaw
