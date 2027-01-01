import CoulombR12.RemovalDetails.Choice

/-! Sharp counts for one selected compatible route, retaining the specified root and any prescribed omission. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RemovalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks
open CoulombR3.Section1 CoulombR3.Section3
attribute [local instance high] Coordinates.Replay.liveEq

open CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Coordinates.Replay
open Coordinates.Range (Branch Mode Order)
open TreeVolume (bridges lost)
open FirstEquality (chords card_chords omitted mem_chords size_tree size_split)
variable {n : ℕ} {H : Full n} {q : Branch H} {J : H.coe.Subgraph}
open Passages Marks Graph Angles Individual Extraction
open CoulombR12.Ordering
open Coordinates.Range (forest_eq)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {k i : ℕ} {b₀ : ℝ} {P : GroupSystem n} {B : VlasovBackground}
  {A : Settings} {w : Coordinates.Range} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {p : Option (Sym2 J.verts)}
open Specification (Lengths)
open Coordinates.Range (LocalLock)
open Successive (Proper orderly)
open PinMoment (edge)
open Seeds (Compatible)
variable {β d M K : ℝ} {cal : Calibration B} {Λ : Finset ℝ}
  {J₄ : H.coe.Subgraph} {cut : Option (Sym2 J₄.verts)}

theorem selected (a : Ordering.Assets w B A β k i H hn hc)
    (s : Ordering.SeedInfo w B A β k hn hc J₄ cut) (ξ₀ : J₄.verts)
    (v₁ : Moments.Lane cal A w Λ d M i P) (bound : Ordering.Bounds w cal A k K d n)
    (small : Pins.rankH (flags B A.ψ (labels hn hc)) H < w.g) :
    ∃ t : Specification.Route w H, t.i = i ∧ t.mode = .specified J₄ ξ₀ cut ∧
      Compatible w B A β k hn hc t ∧
      t.q.deleted.length ≤ 2*(graphNullity H.coe - graphNullity t.J.coe)
        + (2*graphNullity t.J.coe - 1) ∧
      Specification.insideCost t.q t.J ≤ graphNullity t.J.coe - 1 ∧
      bridges t.q - Specification.insideCost t.q t.J ≤ graphNullity H.coe - graphNullity t.J.coe ∧
      bridges t.q ≤ graphNullity H.coe ∧ graphNullity H.coe < w.g := by
  obtain ⟨t,slot,m,c,l⟩ := compatible a s ξ₀ v₁ bound small
  have h := Specification.outer_count t.span t.tree t.held t.conn
  refine ⟨t,slot,m,c,?_,internal_bridges t l,?_,total_bridges t l,a.limits.rank⟩
  · rw [← List.toFinset_card_of_nodup t.nd,←t.eq,Plan.omitted]
    refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ l)
    have p := t.lengths.outer
    omega
  have b := (SeedDetails.restored t).1
  omega

end
end CoulombR12.RemovalDetails
