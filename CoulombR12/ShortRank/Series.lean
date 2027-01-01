import CoulombR12.ShortRank.Slice

/-! R12 short-cover version of ATG RetainSeries. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles SimpleGraph Section2.Sync
open TreeVolume hiding scale
open scoped Interval ContDiff
open TwoChords TwoChords.CoreGraph Lag FirstEquality
open CoulombR12.CoverCuts (Splits Along)
set_option linter.unusedSectionVars false
variable {B : ExtendedBackground} {L : RoughSpatialField}
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

open SimpleGraph.Walk Reduction.Blocks
variable {M : Model V} {L₁ : Scene B V} {l : CoreGraph.Ring G}
    {Y₁ : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ}
    {data : ShortTwo.Preserves B L}
    {c₁ : G.Walk x x}

namespace Model

variable {R₁ : ℝ} {h : Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

def sumBands (d : ℝ) (f : ℝ → Ω → ℝ≥0∞) (u : Ω) :=
  ∑' n, if octave d n ≤ 1 then f (octave d n) u else 0

lemma sumBands_m {f : ℝ → Ω → ℝ≥0∞} (h : ∀ t, Measurable (f t)) :
    Measurable (sumBands d f) := by
  apply Measurable.tsum
  intro i
  by_cases m : octave d i ≤ 1
  · simpa only [m,↓reduceIte] using h (octave d i)
  · simp only [m,↓reduceIte]; exact measurable_const

lemma band_lower {f : ℝ → Ω → ℝ≥0∞} {u : Ω} (h : octave d n ≤ 1)
    (t : α ≤ f (octave d n) u) : α ≤ sumBands d f u := by
  unfold sumBands
  refine le_trans ?_ (le_tsum _ n)
  rwa [ite_eq_left h]

lemma sumBands_swap {f : ℝ → Ω → ℝ≥0∞} {μ : Measure Ω} (h : ∀ t, Measurable (f t)) :
    (∫⁻ u, sumBands d f u ∂μ) =
    ∑' n, if octave d n ≤ 1 then (∫⁻ u, f (octave d n) u ∂μ) else 0 := by
  unfold sumBands
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    by_cases m : octave d n ≤ 1 <;> simp [m]
  intro n
  by_cases m : octave d n ≤ 1
  · simpa only [m,↓reduceIte] using (h (octave d n)).aemeasurable (μ:=μ)
  · simp only [m,↓reduceIte]; exact aemeasurable_const

lemma sumBands_le {f : ℝ → Ω → ℝ≥0∞} {μ : Measure Ω} (p : 0 < d)
    (m : ∀ t, Measurable (f t))
    (h : ∀ t, 0 < t → t ≤ 1 → ∫⁻ u, f t u ∂μ ≤ α * ENNReal.ofReal t⁻¹) :
    (∫⁻ u, sumBands d f u ∂μ) ≤ α * ENNReal.ofReal d⁻¹ * 4 := by
  rw [sumBands_swap m]
  calc
    _ ≤ ∑' n : ℕ, (α * ENNReal.ofReal d⁻¹ * 2) * (2:ℝ≥0∞)⁻¹ ^ n := by
      apply tsum_le_tsum
      intro n
      dsimp only
      split
      next i =>
        refine (h _ (by unfold octave; positivity) i).trans_eq ?_
        rw [show (octave d n)⁻¹ = d⁻¹ * 2 * ((2:ℝ)⁻¹)^n by
          rw [octave, inv_pow]; field_simp,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
          ENNReal.ofReal_ofNat]
        simp only [mul_assoc]
      exact bot_le
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,inv_inv,
        mul_assoc,show (2:ℝ≥0∞)*2 = 4 by norm_num]

lemma time_bands (M : Model V) (data : ShortTwo.Preserves B L)
    (l : CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    timeMass G.edgeFinset (sumBands d (fun t => M.band B L l R t P)) ≤
      sumBands d (M.bandMajor data l R) P := by
  unfold timeMass lmarginal
  rw [show (fun t => sumBands d (fun a => M.band B L l R a P)
      (updateFinset 0 G.edgeFinset t)) = sumBands d (fun a t => M.band B L l R a P
        (updateFinset 0 G.edgeFinset t)) from rfl]
  rw [sumBands_swap (f:=fun a t => M.band B L l R a P (updateFinset 0 G.edgeFinset t))
    (fun i => (M.band_m B L l R i P).comp measurable_updateFinset)]
  refine tsum_le_tsum fun n => ?_
  by_cases h : octave d n ≤ 1
  · simp only [h,↓reduceIte]
    exact time_slice ..
  simp [h]

end Model

end
end CoulombR12.ShortRank
