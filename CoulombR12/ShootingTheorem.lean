import CoulombR12.MainTheorem
import CoulombR12.RankUnits.Preserve

/-! Remark (S). The proof uses the sharp return bound for elastic pairs.
No global extension of the rank test or extra weight hypothesis is used. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open CoulombR3.Section4.Main (iid SolvesA RatesOn MomentLimit PathLimit probability_of_mass)
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

variable {T S t ε : ℝ} {f₀ : PhasePoint → ℝ}

open Returns

open CoulombR3.Section4.Units (divide_clock)

theorem of_shooting (I : C11.Datum) (P : Density T) (e : P.f 0 = I.p) (tp : 0 < T)
    (hs : RankTest.S P) (hc : ElasticRank.ConditionT P) : Units.Result I P := by
  let b := max 1 T
  have bp : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  have h := divide_clock tp bp
  have t : T/b ≤ 1 := (div_le_one bp).mpr (le_max_right ..)
  let Q := Units.rescale P h
  obtain ⟨W,g,_⟩ := ElasticRank.admissible Q h.stop.le
    (RankUnits.preserves_S h rfl hs) (RankUnits.preserves_T h rfl hc)
  refine Units.transfer I e h (Q:=Q) rfl t ⟨_,h.stop,le_rfl,?_⟩
  exact fun _ ep _ => Rates.weaken
    (Rates.proposition_admissible ⟨Q,h.stop,le_rfl,t⟩ W g ep)

/-- The conclusions of Theorem A under the two rank hypotheses of Remark (S). -/
theorem mean_field_shooting (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1) :
    (∀ n : ℕ, 0 < n → ∀ᵐ x ∂iid f₀ n, SolvesA x) ∧
    ∀ T : ℝ, 0 < T → ∀ P : Density T, P.f 0 = f₀ →
      RankTest.S P → ElasticRank.ConditionT P →
      ∃ Φ : ℝ → PhasePoint → PhasePoint, ∃ hΦ : Continuous (uncurry Φ),
        Main.Dynamics f₀ P Φ ∧
        (∀ ε : ℝ, 0 < ε → ε < 1/12 → RatesOn f₀ P.f Φ T ε) ∧
        (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ P.f T p) ∧
        (∀ k : ℕ, 1 ≤ k → PathLimit f₀ hΦ T k) := by
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,probability_of_mass nonnegative mass⟩
  refine ⟨Main.almost_sure_motion I,?_⟩
  intro T tp P e hs hc
  obtain ⟨_,Φ,cont,dyn,result⟩ := of_shooting I P e tp hs hc
  have q := result (1/24) (by norm_num) (by norm_num)
  exact ⟨Φ,cont,dyn,fun ε ep es => (result ε ep es).rates,q.moments,q.paths⟩

end
end CoulombR12
