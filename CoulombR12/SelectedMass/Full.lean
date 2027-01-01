import CoulombR12.SelectedMass.Half

/-! Proposition on selection in the two graph ensembles. Bound the raw surviving mass with the original exponents and the conditional product time law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SelectedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "𝓗" => ConnStampedSubgraph G (Fin m)

theorem proposition_selection {K : ℕ} {δ α ε d : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (hp : 0 < α) (he : 0 < ε) (he' : ε < α/10) (k : ℕ)
    (hd1 : 0 < d) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let r := firstRank (K:=K) (by omega) δ (-64)
    α*(r:ℝ) < 1 →
    (∀ j < r, α < rankThreshold K δ j - rankThreshold K δ (j+1)) →
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧ selectionCut29 ε ≤ c₀ ∧ ∀ c : ℝ, 0 < c → c < c₀ →
    ∀ᶠ N : ℝ in atTop,
    ∀ {U : Type} [Fintype U] {G : SimpleGraph U}
    [DecidableEq U] [DecidableRel G.Adj]
    (F : Finset (Sym2 U)), (F : Set (Sym2 U)) ⊆ G.edgeSet →
    ∀ (ζ : ℝ) {m : ℕ} (μ : Sym2 U → Measure ℝ) [∀ e, IsFiniteMeasure (μ e)]
      (κ : Sym2 U → ℝ → Fin m) (E : Sym2 U → Set ℝ),
    (∀ e l, MeasurableSet {t | κ e t = l}) → (∀ e, MeasurableSet (E e)) →
    (∀ e ∈ G.edgeSet, 0 < (μ e).real univ) →
    (∀ e ∈ G.edgeSet, (μ e).real (E e) ≤ N^(-d) * (μ e).real univ) →
    let M := N^ζ
    let w := fun e => if e ∈ G.edgeSet then (μ e).real univ else 1
    let wl := fun e l => if e ∈ G.edgeSet then (μ e).real {t | κ e t = l}
      else if κ e 0 = l then (1:ℝ) else 0
    let W := weightP (G:=G) M c B (Real.log N) w wl
    (∀ j ≤ r, rankSum F W j ≤ N ^ rankThreshold K δ j) →
    ∀ (A : G.Subgraph) (a s : ℕ → ℝ),
    ((∃ i ≤ r, A = ⊥ ∧ rankSum F W i = N ^ rankThreshold K δ i ∧
      a = plain29 i ∧ s = fun _ => N^(-4/(K:ℝ))) ∨
      (A.Connected ∧ A.edgeSet.ncard ≤ k ∧ seedRank29 F A ≤ r ∧
       N^(-2:ℝ) ≤ capFactor M w A * ∏ e ∈ (Set.toFinite A.edgeSet).toFinset, w e ∧
       a = tilt29 N α (seedRank29 F A) ∧ s = fun _ => N^(-4*α))) →
    let n := ⌊300*c*Real.log N⌋₊
    let keep : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
      stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
      (∀ j ≤ r - stampedRank F H.1,
        extensionWeight F W n H j ≤ N^(ε-α*j) ∧
        (rankThreshold K δ (stampedRank F H.1+j) ≤ -60 →
           extensionWeight F W n H j ≤ N^(-20:ℝ))) ∧
      (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e)
    let P := term F A r a W
    0 < ∑ H, P H ∧
      (∑ H, P H) / 2 ≤ ∑ H,
        if 0 < P H ∧ keep H then P H * assigned29 μ κ E H else 0 := by
  intro g r har gap
  filter_upwards [proposition_2_9_selection_paper hk hd hu hp he he' k hd1 har gap] with B b
  obtain ⟨d₀, dp, dc, hb⟩ := b
  refine ⟨d₀,dp,dc,?_⟩
  intro c hc hcd
  filter_upwards [hb c hc hcd,eventually_gt_atTop 1] with N pick hn
  intro U _ G _ _ F hf ζ m μ _ κ E hm hE hμ hbad M w wl W hz A a s fam n keep P
  have half := pick (G := G) F hf ζ μ κ E hm hE hμ hbad hz A a s fam
  have np : 0 < N := by linarith
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    rcases fam with ⟨j,_,_,_,e,_⟩ | ⟨_,_,_,_,e,_⟩
    · rw [e,plain29]; split <;> simp
    · rw [e,tilt29]; positivity
  have hw' : ∀ e l, 0 ≤ wl e l := by
    intro e l
    unfold wl; split
    · exact measureReal_nonneg
    · split <;> norm_num
  have wh : ∀ H, 0 ≤ W H := weightP_nonneg M c B (Real.log N) w wl hw'
  let T := cutoff29 N α ε (rankThreshold K δ)
  let Good : ConnStampedSubgraph G (Fin m) → Prop := fun H =>
    A ≤ H.1.sub ∧ stampedRank F H.1 < g ∧ graphSizeD c B (Real.log N) H.1 ≤ 100 ∧
    (∀ j ≤ r - stampedRank F H.1, extensionWeight F W n H j ≤ T (stampedRank F H.1) j) ∧
    (∀ e ∈ cyclicEdgesOutside A H, s (stampedRank F H.1) ≤ w e)
  refine retained F A r a W ha wh Good keep ?_ (assigned29 μ κ E) (fun H => measureReal_nonneg) ?_
  · rintro H ⟨_,a₁,a₂,a₃,a₄⟩
    refine ⟨a₁,a₂,?_,a₄⟩
    intro j hj
    exact (extensions hn he hp har (rankThreshold K δ) _ j
      (hj.trans (Nat.sub_le _ _)) _).mp (a₃ j hj)
  · refine half.trans_eq (Finset.sum_congr rfl ?_)
    intro H _
    congr 1

end
end CoulombR12.SelectedMass
