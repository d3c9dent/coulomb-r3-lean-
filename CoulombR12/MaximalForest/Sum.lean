import CoulombR12.MaximalForest.Paths

/-! The chosen lifted forest is spanning and maximizes total edge weight among all spanning alternatives containing the contracted edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MaximalForest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph Sync Reduction Reduction.Blocks
set_option synthInstance.maxSize 8192

variable {V : Type} [Fintype V] {D M : SimpleGraph V}
    {B T U : Finset (Live D M)} {w : Sym2 V → ℝ}
local instance (priority := high) sumEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

lemma count_above (hc : Chords B T w) (sub : U ⊆ B)
    (atree : (liftGraph T).IsAcyclic) (au : (liftGraph U).IsAcyclic) (x : ℝ) :
    (above w U x).card ≤ (above w T x).card := by
  let f : (liftGraph (above w U x)).ConnectedComponent →
      (liftGraph (above w T x)).ConnectedComponent :=
    Quot.lift (liftGraph (above w T x)).connectedComponentMk
      (fun _ _ h => ConnectedComponent.eq.mpr (connected_above hc sub x h))
  have surj : Function.Surjective f := by
    intro c
    induction c using Quot.ind with
    | _ a => exact ⟨(liftGraph (above w U x)).connectedComponentMk a,rfl⟩
  have b := Nat.card_le_card_of_surjective f surj
  have t := live_count (atree.anti (lift_mono
    (show above w T x ⊆ T from Finset.filter_subset ..)))
  have u := live_count (au.anti (lift_mono
    (show above w U x ⊆ U from Finset.filter_subset ..)))
  omega

lemma spans (hc : Chords B T w) (sub : T ⊆ B) (p q : V) :
    (liftGraph B).Reachable p q ↔ (liftGraph T).Reachable p q := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (Set.finite_range w).bddBelow
    have a (S : Finset (Live D M)) : above w S x = S :=
      Finset.filter_true_of_mem fun e _ => hx (Set.mem_range_self _)
    rw [←a B] at h
    simpa only [a] using connected_above hc (Finset.Subset.refl B) x h
  · exact fun h => h.mono (lift_mono sub)

theorem maximum (hc : Chords B T w) (sub : T ⊆ B) (ac : (liftGraph T).IsAcyclic)
    (other : U ⊆ B) (tree : (liftGraph U).IsAcyclic)
    (span : ∀ p q, (liftGraph B).Reachable p q → (liftGraph U).Reachable p q) :
    U.card = T.card ∧ ∑ e ∈ U, w e.val ≤ ∑ e ∈ T, w e.val := by
  have d : Nat.card (liftGraph U).ConnectedComponent =
      Nat.card (liftGraph T).ConnectedComponent :=
    card_connectedComponent_eq_of_reachable_iff fun p q =>
      (show (liftGraph U).Reachable p q ↔ (liftGraph B).Reachable p q from
        ⟨fun h => h.mono (lift_mono other),span p q⟩).trans (spans hc sub p q)
  have eq : U.card = T.card := by
    have a := live_count tree
    have b := live_count ac
    omega
  exact ⟨eq,majorize (fun e : Live D M => w e.val) U T eq (count_above hc other ac tree)⟩

end
end CoulombR12.MaximalForest
