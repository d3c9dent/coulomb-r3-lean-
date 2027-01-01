import CoulombR12.TreeRecords.Root

/-! Both endpoint records of every node, including internal ones. A full binary tree with l leaves has exactly 4l−3 transitions. -/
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

def grid (s N : ℝ) (m : ℕ) := max (s/(2:ℝ)^m) N⁻¹

def entry (X : TestGroup k) (s N b : ℝ) (m j : ℕ) :=
  record X (grid s N m) b (dyadicLeft s m j)

def exitRecord (X : TestGroup k) (s N b : ℝ) (m j : ℕ) :=
  record X (grid s N m) b (dyadicRight s m j)

inductive Logbook (k : ℕ)
  | single (first last : StateToken k)
  | split (first : StateToken k) (l r : Logbook k) (last : StateToken k)

def last : Logbook k → StateToken k
  | .single _ e => e
  | .split _ _ _ e => e

def logbook (s N b : ℝ) (X : TestGroup k) : DyadicTree → ℕ → ℕ → Logbook k
  | .leaf,m,j => .single (entry X s N b m j) (exitRecord X s N b m j)
  | .node l r,m,j => .split (entry X s N b m j) (logbook s N b X l (m+1) (2*j))
      (logbook s N b X r (m+1) (2*j+1)) (exitRecord X s N b m j)

theorem final_record (X : TestGroup k) (s N b : ℝ) (T : DyadicTree) (m j : ℕ) :
    last (logbook s N b X T m j) = exitRecord X s N b m j := by
  cases T <;> rfl

def passes : DyadicTree → ℕ
  | .leaf => 1
  | .node l r => ((1 + passes l) + (1 + passes r)) + 1

theorem pass_count (T : DyadicTree) : passes T + 3 = 4*T.leaves := by
  induction T with
  | leaf => rfl
  | node l r x y => rw [passes,DyadicTree.leaves]; omega

def legal (s N δ C : ℝ) (X : TestGroup k) : DyadicTree → ℕ → ℕ → Prop
  | .leaf,m,j =>
    dyadInterval s m j ⊆ X.J ∧ grid s N m ≤ δ ∧
      (grid s N m)^2 * scaleB X.toGroupSystem (dyadicLeft s m j) (dyadicRight s m j) ≤ C
  | .node l r,m,j => legal s N δ C X l (m+1) (2*j) ∧ legal s N δ C X r (m+1) (2*j+1)

theorem grid_pos (s : ℝ) (n : 0 < N) (m : ℕ) : 0 < grid s N m :=
  lt_of_lt_of_le (inv_pos.mpr n) (le_max_right ..)

theorem grid_step (p : 0 < N) (h : 0 ≤ s) (m : ℕ) :
    grid s N (m+1) ≤ grid s N m ∧ grid s N m ≤ 2*grid s N (m+1) := by
  have a : 0 ≤ s/(2:ℝ)^m := by positivity
  have b := inv_pos.mpr p
  unfold grid
  rw [show s/(2:ℝ)^(m+1) = s/(2:ℝ)^m/2 by rw [pow_succ];field_simp]
  have u := le_max_left (s/(2:ℝ)^m/2) N⁻¹
  have v := le_max_right (s/(2:ℝ)^m/2) N⁻¹
  exact ⟨max_le_max (by linarith) le_rfl,max_le (by linarith) (by linarith)⟩

end
end CoulombR12.TraversalDetails
