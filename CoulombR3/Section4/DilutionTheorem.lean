import CoulombR3.Section4.DilutionWindow
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Dilution
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow CoulombR3.Section4.Units
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I J : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ} {α β : ℝ}


lemma restored (I : Initial) (h : Clock b T S) (R : ℝ)
    (small : S ≤ T₀ (transformed I h.pos R)) :
    ∃ P : ClassicalDensity T, P.f 0 = (dilute I R).p ∧
      (∫ t in Icc 0 T, t * P.D₀ t) ≤ 1/128 := by
  obtain ⟨U,u⟩ := exists_through (transformed I h.pos R)
  let Q := U.shorten small
  have init : Q.f 0 = (transformed I h.pos R).p := u
  refine ⟨rescale Q h.inverse,?_,(clock_budget Q h.inverse).trans_le
    (unshifted_cap Q h.stop.le init small)⟩
  change scaled b⁻¹ Q.f 0 = _
  rw [scaled,mul_zero,init,transformed_eq,density_cancel h.pos]

def factor (T : ℝ) := max 1 (32*T)

lemma factor_pos (T : ℝ) : 0 < factor T := zero_lt_one.trans_le (le_max_left ..)

lemma compressed (st : S ≤ T) : S/factor T ≤ 1/32 := by
  apply (div_le_div_iff₀ (factor_pos T) (by norm_num : (0:ℝ) < 32)).mpr
  linarith [show 32*T ≤ factor T from le_max_right ..]

lemma threshold (I : Initial) (T : ℝ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      1/32 < T₀ (transformed I (third_pos (factor_pos T)) R) := by
  obtain ⟨l,h⟩ := explicit_limit I (third_pos (factor_pos T))
  obtain ⟨c,hc⟩ := eventually_atTop.1 (l.eventually (lt_mem_nhds h))
  exact ⟨max 1 c,zero_lt_one.trans_le (le_max_left ..),fun _ r =>
    hc _ ((le_max_right ..).trans r)⟩

open Averages

/-- The dilution remark following Theorem A. The threshold is chosen
before the particle count, the spatial scale, and the subinterval. -/
theorem arbitrary_finite_time (I : Initial) (tp : 0 < T) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀,
      (∀ x v : R3, (dilute I R).p (x,v) = (R^3)⁻¹ * I.p (R⁻¹ • x,v)) ∧
      (phaseDensity (dilute I R).p).map Prod.snd = (phaseDensity I.p).map Prod.snd ∧
      (∀ n : ℕ, MeasurePreserving (fun x : State n => fun i => (R • (x i).1,(x i).2))
        (copies (phaseDensity I.p) n) (copies (phaseDensity (dilute I R).p) n)) ∧
      Global (phaseDensity (dilute I R).p) ∧ Result (dilute I R) T ∧
        ∀ S : ℝ, 0 < S → S ≤ T → Result (dilute I R) S := by
  obtain ⟨R₀,p,h⟩ := threshold I T
  refine ⟨R₀,p,?_⟩
  intro R r
  have rp := p.trans_le r
  have sub (S : ℝ) (sp : 0 < S) (st : S ≤ T) : Result (dilute I R) S := by
    have w := divide_clock sp (factor_pos T)
    obtain ⟨P,hi,e⟩ := restored I w R ((compressed st).trans (h R r).le)
    exact (admissible_interval _ P hi sp (e.trans_lt (by norm_num))).2
  exact ⟨dilute_formula I rp,velocity_law I rp,product_law I rp,global_motion _,sub T tp le_rfl,sub⟩

end
end CoulombR3.Section4.Dilution
