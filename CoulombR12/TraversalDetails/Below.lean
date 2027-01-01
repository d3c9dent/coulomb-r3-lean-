import CoulombR12.TraversalDetails.Logbook

/-! Each leaf has a unique dyadic address. The proof is independent of whether the horizon is zero. -/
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

def below (m j : ℕ) (p : ℕ × ℕ) := m ≤ p.1 ∧ p.2 / 2^(p.1-m) = j

theorem below_parent {p : ℕ × ℕ} (h : below (m+1) j p) : below m (j/2) p := by
  obtain ⟨l,e⟩ := h
  refine ⟨by omega,?_⟩
  rw [←e,Nat.div_div_eq_div_mul,←pow_succ,show p.1-(m+1)+1=p.1-m by omega]

theorem descendants (T : DyadicTree) (m j : ℕ) :
    (DyadicTree.leafPositions T m j).Nodup ∧
      ∀ p ∈ DyadicTree.leafPositions T m j, below m j p := by
  induction T generalizing m j with
  | leaf => simp [DyadicTree.leafPositions,below]
  | node l r hl hr =>
    obtain ⟨u,x⟩ := hl (m+1) (2*j)
    obtain ⟨v,y⟩ := hr (m+1) (2*j+1)
    rw [DyadicTree.leafPositions]
    constructor
    · refine List.nodup_append.mpr ⟨u,v,?_⟩
      intro p a q b e
      subst q
      have h := (x p a).2.symm.trans (y p b).2
      omega
    intro p hp
    rcases List.mem_append.mp hp with a | a
    · simpa using below_parent (x p a)
    · rw [show j = (2*j+1)/2 by omega]
      exact below_parent (y p a)

end
end CoulombR12.TraversalDetails
