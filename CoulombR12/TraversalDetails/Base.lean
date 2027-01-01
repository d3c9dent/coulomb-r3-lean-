import CoulombR12.TraversalDetails.Logbook

/-! Entering a subtree from a set of possible initial records. At a leaf only the exit record is new. -/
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

def family (B : VlasovBackground) (s N b δ C : ℝ) (f : Fin k → ℕ)
    (T : DyadicTree) (m j : ℕ) (X : TestGroup k) :=
  IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X ∧ legal s N δ C X T m j

def continuation (B : VlasovBackground) (s N b δ C : ℝ) (f : Fin k → ℕ)
    (T : DyadicTree) (m j : ℕ) :=
  ∀ M : TestGroup k → Prop, (∀ X, M X → family B s N b δ C f T m j X) →
    ∀ l, (∀ X, M X → entry X s N b m j = l) →
    Fits M (fun X => logbook s N b X T m j) ((choices k C B.L0)^(passes T))

theorem fixed_leaf (hk : 0 < k) (pn : 0 < N) (bp : 0 < b)
    (sn : 0 ≤ s) (cp : 0 ≤ C) (du : δ ≤ 1) :
    continuation B s N b δ C f .leaf m j := by
  intro M fam l e
  have cn := zero_le_one.trans (choices_one k C B.L0)
  by_cases r : ∃ X, M X
  · obtain ⟨X,h⟩ := r
    have a := (fam X h).2
    rw [legal] at a
    have len : dyadicRight s m j - dyadicLeft s m j ≤ grid s N m := by
      rw [dyadic_length]
      exact le_max_left ..
    have h := leaf_exit (M:=M) (B:=B) (N:=N) (s:=s) (f:=f)
      hk cp bp (grid_pos s pn m) (a.2.1.trans du) (dyadicLeft_le_right sn m j) len
      (fun Y y => by
        obtain ⟨w,v⟩ := fam Y y
        rw [legal] at v
        exact ⟨w,v.1,v.2.2⟩)
      (fun X x Y y => (e X x).trans (e Y y).symm)
    obtain ⟨U,c,w⟩ := h.map (Logbook.single l)
    refine ⟨U,by simpa [passes] using c,fun X x => ?_⟩
    simp only [logbook,e X x]
    exact w X x
  · exact vacant (by positivity) r

theorem enter (h : continuation B s N b δ C f T m j)
    (fam : ∀ X, M X → family B s N b δ C f T m j X)
    (cap : Fits M (fun X => entry X s N b m j) D) :
    Fits M (fun X => logbook s N b X T m j) (D*(choices k C B.L0)^passes T) := by
  have p := zero_le_one.trans (choices_one k C B.L0)
  exact cap.join (by positivity)
    (fun u => h _ (fun X x => fam X x.1) u (fun _ x => x.2))

theorem meet (s : ℝ) (m j : ℕ) :
    dyadicLeft s (m+1) (2*j+1) = dyadicRight s (m+1) (2*j) := by
  unfold dyadicLeft dyadicRight
  push_cast
  rfl

end
end CoulombR12.TraversalDetails
