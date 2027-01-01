import CoulombR12.TraversalDetails.Move

/-! Induct over the actual tree. The count is multiplicative in the three transitions and the two conditional continuation counts. -/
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

theorem split (pn : 0 < N) (bp : 0 < b) (sn : 0 ≤ s)
    (x : continuation B s N b δ C f T (m+1) (2*j))
    (y : continuation B s N b δ C f T' (m+1) (2*j+1)) :
    continuation B s N b δ C f (.node T T') m j := by
  intro M fam l h
  let R := choices k C B.L0
  let A := fun X : TestGroup k => logbook s N b X T (m+1) (2*j)
  let D := fun X : TestGroup k => logbook s N b X T' (m+1) (2*j+1)
  let E := fun X : TestGroup k => exitRecord X s N b m j
  have rp : 0 ≤ R := zero_le_one.trans (choices_one k C B.L0)
  have u (X) (z : M X) := (fam X z).1
  have v (X) (z : M X) := (fam X z).2
  simp only [legal] at v
  have g : Fits M A (R*R^passes T) := enter x (fun X z => ⟨u X z,(v X z).1⟩)
    (child_entry pn bp sn h C B.L0)
  have q : Fits M (fun X => (A X,D X)) (R*R^passes T*(R*R^passes T')) := by
    refine g.paired (by positivity) (fun a => enter y (fun X z => ⟨u X z.1,(v X z.1).2⟩) ?_)
    exact across (T:=T) (l:=a) pn bp (fun X z => z.2) C B.L0
  have w : Fits M (fun X => ((A X,D X),E X)) (R*R^passes T*(R*R^passes T')*R) := by
    refine q.paired rp (fun a => ?_)
    exact upward (T:=T') (l:=a.2) pn bp sn (fun X z => congrArg Prod.snd z.2) C B.L0
  obtain ⟨S,card,a⟩ := w.map (fun z => Logbook.split l z.1.1 z.1.2 z.2)
  refine ⟨S,?_,fun X z => ?_⟩
  · simp only [passes,pow_add,pow_one]
    exact card
  · simp only [logbook,h X z]
    exact a X z

theorem traverse (hk : 0 < k) (pn : 0 < N) (bp : 0 < b)
    (sn : 0 ≤ s) (cp : 0 ≤ C) (du : δ ≤ 1) (T : DyadicTree) (m j : ℕ) :
    continuation B s N b δ C f T m j := by
  induction T generalizing m j with
  | leaf => exact fixed_leaf hk pn bp sn cp du
  | node l r hl hr => exact split pn bp sn (hl _ _) (hr _ _)

end
end CoulombR12.TraversalDetails
