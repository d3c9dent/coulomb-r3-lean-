import CoulombR3.Section3.StartCycles

/-! The initial rank argument only needs a degree bound for the
heavy graph. This permits isolated marks of arbitrary weight. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Reduction Counting Start
namespace CoulombR12.Opening
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] {G D : SimpleGraph V} {n m k g : ℕ}
  {N M R C L A B t r u ζ δ ξ : ℝ} {w : Sym2 V → ℝ} {J : Finset (Sym2 V)}

def Two (w : Sym2 V → ℝ) (N : ℝ) :=
  ∀ (D : SimpleGraph V) (H : D.Subgraph), (∀ e ∈ H.edgeSet, N^heavy ≤ w e) →
    ∀ v, H.coe.degree v ≤ 2

theorem chords_bound (hg : Two w N) (H : G.Subgraph) :
    3 * (peakSet w N (chords w H)).card ≤ (peakSet w N (edges H)).card := by
  obtain ⟨a,cut⟩ := closed_cut w (N^heavy)
  let J := subgraphAbove w H a
  have deg := hg _ J fun e h => (cut e).mp ((mem_edgeSet_subgraphAbove_iff _ _ _ _).mp h).2
  have eq : peakSet w N (chords w H) =
      (Set.toFinite (J.edgeSet \ (kruskalForest w H).edgeSet)).toFinset := by
    ext e
    simp [peakSet,chords,edges,J,mem_edgeSet_subgraphAbove_iff,cut]
    tauto
  change 3 * (peakSet w N (chords w H)).card ≤ (peakSet w N (edges H)).card
  rw [eq,peak_card _ a cut,←Set.ncard_eq_toFinset_card,kruskalForest_chords_above_ncard,
    ←coe_edgeSet_ncard]
  exact nullity_two J.coe fun v => le_trans (degree_eq _ _ _ _).le (deg v)

lemma costs (hg : Two w N) (H : ConnStampedSubgraph G (Fin m))
    (J : Finset (Sym2 V)) (hj : ∀ e ∈ H.1.sub.edgeSet, e ∈ J → N ^ heavy ≤ w e) :
    2 * hot w N H.1.sub ≤ boostCount w N H.1.sub ∧
    stampedRank J H.1 ≤ 2 * boostCount w N H.1.sub + cold w N H.1.sub := by
  let L := H.1.sub
  have e : distinguishedCount J H.1 ≤ (peakSet w N (edges L)).card := by
    rw [distinguishedCount,← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro f h
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h.1,hj _ h.1 h.2⟩
  have p : 3 * hot w N L ≤ (peakSet w N (edges L)).card := chords_bound hg L
  have q := hot_split w N L
  have c := hot_cold w N L
  have r := (chord_count w H J).2
  change stampedRank J H.1 ≤ (chords w L).card + _ at r
  change 2 * hot w N L ≤ boostCount w N L ∧ stampedRank J H.1 ≤ 2 * boostCount w N L + cold w N L
  omega

end
end CoulombR12.Opening
