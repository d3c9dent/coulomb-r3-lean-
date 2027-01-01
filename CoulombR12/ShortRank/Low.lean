import CoulombR12.ShortRank.Cover

/-! R12 short-cover version of ATG RetainLow. -/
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

variable (g : Twice G) (rd : M.ready (allFree data V) G Finset.univ)
    (count : Fintype.card V ≤ k) (hc : 4 ≤ M.C) (fit : ∀ e, M.p e ≤ M.C * M.q e)
    (big : 0 ≤ R) (pd : 0 < d)

include g rd count hc fit big pd in
/-- §3.21, l:intlow for the two-chord model. The given cycle need not be
induced. A chord can cost a factor two in the minimum span. The sum over
all smaller inverse spans is geometric. -/
theorem low_bound (cy : c₁.IsCycle) :
    M.low B L G c₁.edges.toFinset R d ≤
      16 * lowConst B L M.C R k * M.fee * ENNReal.ofReal d⁻¹ := by
  obtain ⟨i,j,s,t⟩ := choose_rings g cy
  have price₀ (l : CoreGraph.Ring G) :
      (∫⁻ P, sumBands (d/2) (M.bandMajor data l R) P) ≤
        lowConst B L M.C R k * M.fee * ENNReal.ofReal (d/2)⁻¹ * 4 :=
    sumBands_le (by positivity) (fun _ => M.bandMajor_m ..)
      (fun _ a h => phase_band g rd count hc fit big l a h)
  unfold low
  refine (lintegral_mono (cover_times rd hc pd s t R)).trans ?_
  have mi : Measurable (sumBands (d/2) (M.bandMajor data i R)) :=
    sumBands_m fun _ => M.bandMajor_m ..
  rw [lintegral_add_left mi]
  refine (add_le_add (price₀ i) (price₀ j)).trans_eq ?_
  rw [←two_mul,show (d/2)⁻¹ = d⁻¹ * 2 by field_simp,
    ENNReal.ofReal_mul (by positivity), show ENNReal.ofReal 2 = 2 by norm_num,
    show (16:ℝ≥0∞) = 2*2*4 by norm_num]
  ac_rfl

end Model

end
end CoulombR12.ShortRank
