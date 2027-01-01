import CoulombR12.ShortRank.Off

/-! R12 short-cover version of ATG RetainSlice. -/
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

def band (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) (τ : Sym2 V → ℝ) :=
  M.lap B L l R d (Spread.skim l.rim P) (τ ∘ l.label) * M.exterior B L l P τ

def bandMajor (M : Model V) (data : ShortTwo.Preserves B L)
    (l : CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :=
  M.lapMass B L l R d (Spread.skim l.rim P) *
    M.cost (allFree data V) (outside G l.rimᶜ) l.rimᶜ P

lemma band_m (M : Model V) (B : ExtendedBackground) (L : RoughSpatialField)
    (l : CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    Measurable (M.band B L l R d P) := by
  have t : Measurable (fun τ : Sym2 V → ℝ => τ ∘ l.label) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact (((M.lap_m ..).of_uncurry_left (x:=Spread.skim l.rim P)).comp t).mul (M.exterior_m ..)

lemma bandMajor_m (M : Model V) (data : ShortTwo.Preserves B L)
    (l : CoreGraph.Ring G) (R d : ℝ) : Measurable (M.bandMajor data l R d) :=
  ((M.lapMass_m ..).comp (Spread.skim_m _)).mul (M.cost_m ..)

lemma time_slice (M : Model V) (data : ShortTwo.Preserves B L)
    (l : CoreGraph.Ring G) (R d : ℝ) (P : V → PhasePoint) :
    timeMass G.edgeFinset (M.band B L l R d P) ≤ M.bandMajor data l R d P := by
  have s : ∀ i, l.label i ∉ (outside G l.rimᶜ).edgeFinset :=
    fun i => (Finset.mem_sdiff.mp (show l.label i ∈ G.edgeFinset \
      (outside G l.rimᶜ).edgeFinset by rw [off_eq l]; exact l.in_arcs i)).2
  apply separate (f:=M.lap B L l R d (Spread.skim l.rim P))
    (g:=M.exterior B L l P) l.label_inj (edge_split l) s
    (M.lap_m ..).of_uncurry_left (M.exterior_m ..)
  intro τ
  exact le_of_eq (M.unstamped B _ _ (lines_m B L P) τ)

lemma ready.off (r : M.ready (allFree data V) G Finset.univ) (l : CoreGraph.Ring G) :
    M.ready (allFree data V) (outside G l.rimᶜ) l.rimᶜ :=
  ⟨fun _ _ => rfl,
    fun i _ u v a c => r.2.1 i (Finset.mem_univ i) u v a.1 c.1,
    fun h i j a => r.2.2.1 h i j a.1,r.2.2.2.1.ring l,r.2.2.2.2⟩

lemma phase_slice (g : Twice G) (r : M.ready (allFree data V) G Finset.univ)
    (l : CoreGraph.Ring G) (R d : ℝ) :
    ∫⁻ P, M.bandMajor data l R d P ≤
      ShortLag.bill B L l.circ M.C R d (M.p ∘ l.label) (M.q ∘ l.label) *
        (2 * M.bill B ^ l.rimᶜ.card * M.fee) := by
  have e : Finset.univ = Finset.univ.image (fun i : l.rim => i.val) ∪ l.rimᶜ := by
    ext i
    simp
  change (∫⁻ P, M.bandMajor data l R d P ∂Measure.pi (fun _ : V => volume)) ≤ _
  rw [←lap_integral,lintegral_eq_lmarginal_univ 0]
  exact separate (f:=M.lapMass B L l R d) (g:=M.cost (allFree data V)
    (outside G l.rimᶜ) l.rimᶜ) Subtype.val_injective e (by simp)
    (M.lapMass_m ..) (M.cost_m ..) (rank_one (off_ring g l.cycle l.clean) (r.off _)) _

end Model

end
end CoulombR12.ShortRank
