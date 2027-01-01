import CoulombR12.ConcentrationDetails.Envelope

/-! The six scalar second-moment and measurability bounds on the same set of windows. -/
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

theorem measurable (B : VlasovBackground) (ab : a ≤ b) (sub : Icc a b ⊆ Icc 0 B.T)
    (rp : 0 < R) (x : ContinuousOn X (Icc a b)) (v : ContinuousOn V (Icc a b)) :
    ∀ r, Measurable (tests B X V R (Icc a b) r) := by
  rintro (r|r)
  · fin_cases r
    · exact measurable_probeHit20Var B X V R ab sub rp x v
    · exact measurable_probeAVar B X V R x v
    exact measurable_probeThirdVar B X V R x v
  exact (EuclideanSpace.proj r).continuous.measurable.comp (measurable_probeFieldVar B X V R x v)

theorem second (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 256 ≤ n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : CharacteristicSample B n Ω)
      {R : ℝ}, ProbeScaleOK n R → ∀ s ∈ Icc 0 B.T,
      ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i a b, 0 ≤ a → a ≤ b → b ≤ s → b-a ≤ 2 * probeH n → ∀ j r,
        (∫ ω, (tests B (P.x i) (P.v i) R (Icc a b) r (S.Z j ω))^2 ∂S.P) ≤
          C*probeH n*probeLog n := by
  obtain ⟨A,ap,u⟩ := probeHit20Var_mean_and_second.{u} B K
  obtain ⟨D,dp,v⟩ := probeAVar_mean_and_second.{u} B K
  obtain ⟨F,fp,w⟩ := probeThirdVar_mean_and_second.{u} B K
  obtain ⟨G,gp,z⟩ := probeFieldVar_mean_and_second.{u} B K
  let C := A+D+F+G
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n ns Ω _ S R ok s st k P h i a b l ab e q j r
  obtain ⟨Q,m,x,y⟩ := realize h (by omega) ok st.2 i
  rw [←x,←y]
  have l₁ := large ns
  have lp := zero_lt_one.trans_le l₁
  have hp := probeH_pos (show 1 < n by omega)
  have f : R*(Real.log (n:ℝ))^2 ≤ Real.sqrt R / 2 := ok.2.2.2.1
  have g : R*(Real.log (n:ℝ))^2 ≤ Real.sqrt R := f.trans (half_le_self (Real.sqrt_nonneg _))
  have r₁ := (scale ns ok).2.1
  have inc (d : ℝ) (e : d ≤ C) : d*probeH n*probeLog n ≤ C*probeH n*probeLog n := by gcongr
  rcases r with r|r
  · fin_cases r
    · refine ((u ns S R s ok.1 ok.2.1 ok.2.2.1 (by linarith) st.1 st.2
        Q i m j a b l ab e q).2.trans ?_)
      exact (le_mul_of_one_le_right (by positivity) l₁).trans (inc A (by dsimp [C]; linarith))
    · exact (v ns S R s ok.1 r₁ ok.2.2.1 g st.1 st.2 Q i m a b l ab e q j).2.trans
        (inc D (by dsimp [C]; linarith))
    exact (w ns S R s ok.1 r₁ ok.2.2.1 g st.1 st.2 Q i m a b l ab e q j).2.trans
      (inc F (by dsimp [C]; linarith))
  exact (z ns S R s ok.1 r₁ ok.2.2.1 g st.1 st.2 Q i m a b l ab e q j r).2.trans
    (inc G (by dsimp [C]; linarith))

end
end CoulombR12.ConcentrationDetails
