import CoulombR12.Successive.Unlock

/-! The simplified clock convention leaves every deletion, stage and rate intact. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 Coordinates Coordinates.Replay Reduction.Blocks
open Coordinates.Range (Order Branch)
variable {n k i j : ℕ} {H : Full n}
    {V : Set (Fin n)} {M : SimpleGraph V} {L L' : Layout V} {d : V → ℕ}
    {a b x y : V} {e g : Sym2 V} {Z : Finset (Sym2 V)} {rates : Replay.Rates V}
    {s : Replay.Move V} {l : List (Replay.Move V)}

def clear (M : SimpleGraph V) : Move V → Move V
  | .ordinary e (some g) => if FreeAt M e g then .ordinary e none else .ordinary e (some g)
  | a => a

lemma edges_eq (M : SimpleGraph V) (s : Move V) : (clear M s).edges = s.edges := by
  cases s with
  | weak => rfl
  | group => rfl
  | ordinary e r =>
    cases r with
    | none => rfl
    | some g => simp only [clear]; split <;> rfl

lemma approved (h : Approve L M rates i Z s) : Approve L M rates i Z (clear M s) := by
  cases s with
  | weak => exact h
  | group => exact h
  | ordinary e r =>
    cases r with
    | none => exact h
    | some g =>
      simp only [clear]
      split
      next p => exact drop_lock h p
      exact h

lemma stable (M : SimpleGraph V) (l : List (Move V)) :
    covered (l.map (clear M)) = covered l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,covered_cons,edges_eq,ih,covered_cons]

lemma manual (m : Manual L M rates Z i l j) : Manual L M rates Z i (l.map (clear M)) j := by
  induction m with
  | nil => exact .nil _
  | cons h v _ ih =>
    rw [List.map_cons]
    refine .cons ?_ ?_ ih
    · rw [stable]; exact approved h
    rw [edges_eq,stable]
    exact v

lemma remains (m : Move.ordinary e (some g) ∈ l.map (clear M)) : ¬FreeAt M e g := by
  obtain ⟨a,_,eq⟩ := List.mem_map.mp m
  cases a with
  | weak => cases eq
  | group => cases eq
  | ordinary a o =>
    cases o with
    | none => cases eq
    | some b =>
      simp only [clear] at eq
      split at eq
      · cases eq
      next q =>
        cases eq
        exact q

end
end CoulombR12.Successive
