import CoulombR12.ShortRank.High
import CoulombR3.Section3.RetainSeparate

/-! Integrating marked edges without dropping their short intervals. -/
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

namespace Model

def timeMass (E : Finset (Sym2 V)) (f : (Sym2 V → ℝ) → ℝ≥0∞) :=
  lmarginal (fun _ => (volume : Measure ℝ)) E f 0

def stamped (M : Model V) (E : Finset (Sym2 V)) (J : Set ℝ)
    (Y₁ : V → ℝ → PhasePoint) (τ : Sym2 V → ℝ) :=
  ∏ e ∈ E, (M.tag e ∩ J).indicator (M.test Y₁ e) (τ e)

lemma stamped_m (M : Model V) (E : Finset (Sym2 V)) (m : MeasurableSet J)
    (h : ∀ i, Measurable (Y₁ i)) : Measurable (M.stamped E J Y₁) := by
  apply Finset.measurable_prod
  intro i _
  have g : Family (fun _ : ℝ => Y₁) := fun j => (h j).comp measurable_snd
  have e : Measurable (M.test Y₁ i) := g.test measurable_id i
  exact (e.indicator ((M.measurable i).inter m)).comp (measurable_pi_apply i)

lemma unstamped (M : Model V) (B : ExtendedBackground) (D : SimpleGraph V) (S : Finset V)
    (h : ∀ i, Measurable (Y₁ i)) (τ : Sym2 V → ℝ) :
    lmarginal (fun _ => (volume : Measure ℝ)) D.edgeFinset
      (M.stamped D.edgeFinset (M.window B D S Y₁) Y₁) τ = M.product B D S Y₁ := by
  have g : Family (fun _ : ℝ => Y₁) := fun j => (h j).comp measurable_snd
  have m : MeasurableSet (M.window B D S Y₁) := g.window measurable_id
  have e (i : Sym2 V) : Measurable (M.test Y₁ i) := g.test measurable_id i
  unfold stamped
  rw [many_marks (fun i => (M.tag i ∩ M.window B D S Y₁).indicator (M.test Y₁ i))
    (fun i => (e i).indicator ((M.measurable i).inter m))]
  exact Finset.prod_congr rfl (fun i _ => lintegral_indicator ((M.measurable i).inter m) _)

def allFree (data : ShortTwo.Preserves B L) (V : Type) : Scene B V where
  field := L
  vol := data
  view _ := path B L
  borel _ := (move_m B L).comp (measurable_snd.prodMk measurable_fst)
  cont _ z := ((L.flow (Kick.zero B) (g:=fun _ => 0) integrableOn_zero).continuousOn z).congr
    (fun _t ht => move_at ht z)

def strict (M : Model V) (B : ExtendedBackground) (G : SimpleGraph V)
    (Y₁ : V → ℝ → PhasePoint) :=
  M.window B G Finset.univ Y₁ ∩
    {t | ∀ i j, i ≠ j → M.cap B (Y₁ i) (Y₁ j) t M.fee}

lemma Family.strict {H₁ : Ω → V → ℝ → PhasePoint} {u : Ω → ℝ}
    (h : Family H₁) (m : Measurable u) :
    Known fun o => u o ∈ M.strict B G (H₁ o) :=
  (h.window m).both (Known.all fun i => Known.all fun j =>
    (Known.const _).imp (cap_m (h i) (h j) m))

lemma strict_off (M : Model V) (B : ExtendedBackground) (G : SimpleGraph V)
    (Y₁ : V → ℝ → PhasePoint) (S : Finset V) :
    M.strict B G Y₁ ⊆ M.window B (outside G S) S Y₁ :=
  fun _ h => ⟨h.1.1,fun i j a => h.1.2.1 i j a.1,fun i _ j _ t => h.2 i j t⟩

def lowPoint (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (R d : ℝ) (P : V → PhasePoint)
    (τ : Sym2 V → ℝ) :=
  let Y₁ := fun i => path B L (P i)
  if P ∈ boxPhase R V ∧ Wide E τ d then
    M.stamped G.edgeFinset (M.strict B G Y₁) Y₁ τ else 0

def low (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (R d : ℝ) :=
  ∫⁻ P, timeMass G.edgeFinset (M.lowPoint B L G E R d P)

def high (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V)
    (S : Finset V) (P : V → PhasePoint) :=
  mass S (fun z => timeMass G.edgeFinset (M.stamped G.edgeFinset
    (M.window B G S (L₁.lines z)) (L₁.lines z))) P

theorem high_bound (r : Rooted G S 2) (j : M.ready L₁ G S)
    (l : (live G S).card ≤ 2) (P : V → PhasePoint) :
    M.high L₁ G S P ≤ M.allowance B S.card := by
  have e (z) : timeMass G.edgeFinset (M.stamped G.edgeFinset
      (M.window B G S (L₁.lines z)) (L₁.lines z)) = M.cost L₁ G S z :=
    M.unstamped B G S (fun i => (L₁.borel i).of_uncurry_left) 0
  unfold high
  simp_rw [e]
  exact rank_two r j l P

end Model

end
end CoulombR12.ShortRank
