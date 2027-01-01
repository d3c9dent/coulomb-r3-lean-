import CoulombR12.ShortRank.Timed
import CoulombR12.CoverCuts.Rim
import CoulombR12.ShortLag.Limit

/-! R12 short-cover version of ATG RetainLap. -/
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

def lap (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) (P₀ : l.rim → PhasePoint) (t : l.rim → ℝ) :=
  if P₀ ∈ boxPhase R l.rim ∧ ShortLag.dates B L M.C d t then
    ∏ i, edgeW B L l.circ M.C (M.p ∘ l.label) (M.q ∘ l.label) P₀ t i else 0

def lapMass (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) (P₀ : l.rim → PhasePoint) :=
  ∫⁻ t, M.lap B L l R d P₀ t

lemma lap_m (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) :
    Measurable (uncurry (M.lap B L l R d)) := by
  have w : MeasurableSet {z : (l.rim → PhasePoint) × (l.rim → ℝ) |
      z.1 ∈ boxPhase R l.rim ∧ ShortLag.dates B L M.C d z.2} :=
    (measurable_fst boxPhase_m).inter (measurable_snd ShortLag.dates_m)
  refine Measurable.ite w (Finset.measurable_prod _ (fun i _ => ?_)) measurable_const
  have h (j : l.rim) : Measurable (fun z : (l.rim → PhasePoint) × (l.rim → ℝ) =>
      move B L (z.2 i) (z.1 j)) :=
    (move_m B L).comp (((show Measurable (fun z : l.rim → ℝ => z i) from measurable_pi_apply i).comp measurable_snd).prodMk
      ((show Measurable (fun z : l.rim → PhasePoint => z j) from measurable_pi_apply j).comp measurable_fst))
  have a := h i
  have b := h (l.circ.pred i)
  exact Measurable.ite ((Known.le (a.fst.sub b.fst).norm measurable_const).both
    (Known.le (a.snd.sub b.snd).norm measurable_const)) measurable_const measurable_const

lemma lapMass_m (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) : Measurable (M.lapMass B L l R d) :=
  (M.lap_m ..).lintegral_prod_right'

lemma lap_integral (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) :
    ∫⁻ z, M.lapMass B L l R d z =
      ShortLag.bill B L l.circ M.C R d (M.p ∘ l.label) (M.q ∘ l.label) := by
  unfold lapMass ShortLag.bill
  rw [lintegral_lintegral_swap (M.lap_m ..).aemeasurable,←lintegral_indicator ShortLag.dates_m]
  apply lintegral_congr
  intro t
  by_cases e : ShortLag.dates B L M.C d t
  · rw [indicator_of_mem (show t ∈ {τ | ShortLag.dates B L M.C d τ} from e),
      ←lintegral_indicator boxPhase_m]
    exact lintegral_congr fun z => by simp [lap,e,indicator]
  rw [indicator_of_notMem (show t ∉ {τ | ShortLag.dates B L M.C d τ} from e)]
  simp [lap,e]

lemma arcs_prod (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (P : V → PhasePoint) (τ : Sym2 V → ℝ) :
    (∏ e ∈ l.arcs, M.test (fun i => path B L (P i)) e (τ e)) =
      ∏ i, edgeW B L l.circ M.C (M.p ∘ l.label) (M.q ∘ l.label) (Spread.skim l.rim P)
        (τ ∘ l.label) i := by
  rw [←Finset.prod_coe_sort, ← l.name.prod_comp]
  rfl

end Model

end
end CoulombR12.ShortRank
