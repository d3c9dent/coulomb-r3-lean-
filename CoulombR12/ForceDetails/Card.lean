import CoulombR12.ForceDetails.Forces

/-! The manuscript exceptional set. In particular, a one-edge weight above one alone does not put a label in this set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}
variable {U H : Finset (Fin n)} {J : Set ℝ}

def aside (P : GroupSystem n) (T A β : ℝ) (i : Fin n) (U : Finset (Fin n))
    (f : Fin n → Fin n) (H : Finset (Fin n)) :=
  H ∪ (U ∪ {i}) ∪
    Finset.univ.filter (fun j : Fin n =>
      j ≠ i ∧ P.N ^ β < bulkWeight P T A j (f j) ∧ f j ≠ i ∧
      probeLog n ^ (-4:ℝ) ≤ bulkWeight P T A i j * bulkWeight P T A j (f j))

theorem cardinality (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n) (lp : 2 ≤ probeLog n)
    (bp : 0 < β) (cp : 0 ≤ C) (ap : 0 < A)
    (arm : bulkArmCondition P B.T A ⌊probeLog n⌋₊ C)
    (tree : bulkTreeCondition P B.T A (bulkK0 β)) (f : Fin n → Fin n)
    (ne : ∀ j, f j ≠ j)
    (mx : ∀ j k, k ≠ j → bulkWeight P B.T A j k ≤ bulkWeight P B.T A j (f j))
    (adm : IsBulkAdmissible (bulkStrongGraph P B.T A β) (bulkK0 β) i U)
    (inc : (H.card:ℝ) ≤ D*n*R^2*probeH n) :
    ((aside P B.T A β i U f H).card:ℝ) ≤
       D*n*R^2*probeH n + (2*(bulkK0 β:ℝ)+1) +
         (bulkK0 β:ℝ)*Real.exp (2*C)*probeLog n^5 := by
  have z := bulkWeight_nonneg_of_physical B S ω s P p ap np
  have w := card_rowTwoHeavy_le P B.T A β C cp p.2.2.2.2.1 lp bp i f ne mx tree arm z
  have u : (U.card:ℝ) ≤ 2*(bulkK0 β:ℝ) := by exact_mod_cast adm.2.2.le
  have union (a b : Finset (Fin n)) : ((a ∪ b).card:ℝ) ≤ (a.card:ℝ) + b.card :=
    by exact_mod_cast Finset.card_union_le a b
  have v := union U {i}
  rw [Finset.card_singleton,Nat.cast_one] at v
  unfold aside
  exact (union _ _).trans (add_le_add ((union _ _).trans
    (add_le_add inc (v.trans (add_le_add_left u 1)))) w)

end
end CoulombR12.ForceDetails
