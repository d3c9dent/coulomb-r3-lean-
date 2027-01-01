import CoulombR3.Section3.SeedSchedule

/-! With no protected root, every color needs its own discarded internal edge unless there are no deletions. -/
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

variable {W E C : Type} [Fintype W] [Fintype E]

theorem unrooted [Fintype C] (l r : E → W) (link : Linked l r)
    (U : Finset E)
    (f : W → C) (onto : Function.Surjective f) (mono : ∀ i ∈ U, f (l i) = f (r i))
    (cut : ∀ c, 
      (∀ i, meets l r f c i → f (l i) = f (r i) → i ∈ U) →
      ∀ i, meets l r f c i → i ∈ U)
    (x : W)
    (num : U.card + Fintype.card C = Fintype.card W) :
    Fintype.card E - U.card ≤ 2*(Fintype.card E+1-Fintype.card W) - 1 := by
  let X := Finset.univ.filter (fun e => f (l e) ≠ f (r e))
  let Y := Finset.univ.filter (fun e => e ∉ U ∧ f (l e) = f (r e))
  by_cases z : ∀ e, e ∈ U
  · have e : U = Finset.univ := Finset.eq_univ_of_forall z
    simp [e]
  push Not at z
  obtain ⟨u,no⟩ := z
  have covers : (Finset.univ : Finset C) ⊆ Y.image (fun e => f (l e)) := by
    intro c hc
    by_contra miss
    have free (e) (t : meets l r f c e) (h : f (l e) = f (r e)) : e ∈ U := by
      by_contra z
      exact miss (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩,
        t.elim id (fun u => h.trans u)⟩)
    have nc := cut c free
    obtain ⟨y,hy⟩ := onto c
    have all := link {y | f y = c} ⟨y,hy⟩ (by
      intro e
      have h : meets l r f c e → f (l e) = f (r e) := by
        intro t
        exact mono _ (nc e t)
      exact ⟨fun a => (h (.inl a)).symm.trans a,fun a => (h (.inr a)).trans a⟩)
    apply no
    exact nc u (Or.inl (show l u ∈ {y | f y = c} from all.symm ▸ mem_univ _))
  have b := (Finset.card_le_card covers).trans Finset.card_image_le
  rw [Finset.card_univ] at b
  have a' := color_count l r link X f (fun e h => by simpa [X] using h) x
  rw [show Finset.univ.image f = Finset.univ by
        ext z; simp [onto z],Finset.card_univ] at a'
  have dis : Disjoint X Y := by simp [X,Y,Finset.disjoint_left]; grind
  have eq : X ∪ Y = Finset.univ \ U := by
    ext e; simp [X,Y]; have := mono e; tauto
  have cnt := Finset.card_union_of_disjoint dis
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at cnt
  omega

end
end CoulombR12.RemovalDetails
