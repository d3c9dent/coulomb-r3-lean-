import CoulombR12.ConcentrationDetails.Second

/-! The joint centered deviation event at tolerance Rh for the manuscript's actual six coordinates, with no positive lower bound on the window length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ConcentrationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {S : CharacteristicSample B n Ω} {j : Fin n} {g : PhasePoint → ℝ}

open ProbeDetails

theorem concentration (B : VlasovBackground) (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 256 ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      {R : ℝ}, ProbeScaleOK n R → ∀ s ∈ Icc 0 B.T,
      ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i a b, 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ 2 * probeH n → ∀ j,
        let E := failure S j (P.x i) (P.v i) R (Icc a b)
        MeasurableSet E ∧ S.P.real E ≤ 12 * Real.exp (-(c*(n:ℝ)*R^2*probeH n/probeLog n)) := by
  obtain ⟨A,ap,z⟩ := envelope.{u} B K
  obtain ⟨D,dp,d⟩ := second.{u} B K
  refine ⟨cost (A+D),by unfold cost; positivity,?_⟩
  intro n ns Ω _ S R ok s st k P h i a b l ab e q j
  have np : 1 < n := by omega
  have hp := probeH_pos np
  have lp := probeLog_pos np
  have rp := ok.1
  have sub : Icc a b ⊆ Icc 0 s := Icc_subset_Icc l e
  have x := P.hx_cont i
  have v := P.hv_cont i
  rw [h.start,h.finish] at x v
  apply six np (by positivity : 0 < A+D) rp
  intro r
  refine ⟨measurable B ab (sub.trans (Icc_subset_Icc_right st.2)) rp (x.mono sub) (v.mono sub) r,
    (d ns S ok s st P h i a b l ab e q j r).trans ?_, fun ω =>
      (z ns S ok s st P h i _ sub j ω r).trans ?_⟩
  · gcongr
    exact le_add_of_nonneg_left ap.le
  gcongr
  exact le_add_of_nonneg_right dp.le

theorem exponent (hp : 0 < probeH n) (lp : 0 < probeLog n) (R c : ℝ) :
    12 * Real.exp (-(c*(n:ℝ)*(R * probeH n)^2 /
      (probeH n*probeLog n + (probeLog n/R)*R*probeH n))) =
    12 * Real.exp (-(c/2*(n:ℝ)*R^2*probeH n/probeLog n)) := by
  by_cases p : R = 0
  · simp [p]
  congr 3
  field_simp
  ring

end
end CoulombR12.ConcentrationDetails
