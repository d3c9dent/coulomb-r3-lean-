import CoulombR12.TraversalDetails.Base

/-! The only three grid transitions at a split are descent into the left child, transfer across the midpoint, and return from the right child. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TraversalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}
open TreeRecords
variable {M : TestGroup k → Prop} {T T' : DyadicTree}

theorem child_entry {l : StateToken k} (pn : 0 < N) (bp : 0 < b) (sn : 0 ≤ s)
    (e : ∀ X, M X → entry X s N b m j = l) (C L : ℝ) :
    Fits M (fun X => entry X s N b (m+1) (2*j)) (choices k C L) := by
  simp only [entry,dyadicLeft_left_child]
  exact pass (grid_pos s pn m) (grid_pos s pn (m+1)) bp (grid_step pn sn m).2
    (fun X x Y y => (e X x).trans (e Y y).symm) C L

theorem across {l : Logbook k} (pn : 0 < N) (bp : 0 < b)
    (e : ∀ X, M X → logbook s N b X T (m+1) (2*j) = l) (C L : ℝ) :
    Fits M (fun X => entry X s N b (m+1) (2*j+1)) (choices k C L) := by
  simp only [entry,meet]
  have u := grid_pos s pn (m+1)
  refine pass u u bp (by linarith) (fun X x Y y => ?_) C L
  have a := congrArg last ((e X x).trans (e Y y).symm)
  rw [final_record,final_record] at a
  exact a

theorem upward {l : Logbook k} (pn : 0 < N) (bp : 0 < b) (sn : 0 ≤ s)
    (e : ∀ X, M X → logbook s N b X T (m+1) (2*j+1) = l) (C L : ℝ) :
    Fits M (fun X => exitRecord X s N b m j) (choices k C L) := by
  have h := (grid_step pn sn m).1
  have p := grid_pos s pn m
  refine pass (grid_pos s pn (m+1)) p bp (by linarith) (fun X x Y y => ?_) C L
  have a := congrArg last ((e X x).trans (e Y y).symm)
  simp only [final_record,exitRecord,dyadicRight_right_child] at a
  exact a

end
end CoulombR12.TraversalDetails
