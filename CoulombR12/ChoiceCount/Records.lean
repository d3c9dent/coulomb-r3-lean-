import CoulombR12.ChoiceCount.Costs

/-! Count the actual records at fixed rank, and then sum over all allowed ranks. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChoiceCount
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3 Coordinates Coordinates.Range Coordinates.Replay
open FirstEquality Counting
variable {N n k m g J : ℕ} {H : Full N} {r : Coordinates.Range}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.J

/-- All ranks of the ordinary extraction, or a specified route. -/
abbrev Record (r : Coordinates.Range) (H : Full N) :=
  (Σ i : Fin r.g, Ticket r i.val H) ⊕ Specification.Route r H

def coeff (r : Coordinates.Range) := r.g * plainCoeff r + specCoeff r

theorem records (r : Coordinates.Range) (H : Full N) :
    SizeAt H.edgeSet.ncard (coeff r) (specDegree r) 6 (Record r H) := by
  let k := H.edgeSet.ncard
  have h (i : Fin r.g) : Fintype.card (Ticket r i.val H) ≤
      plainCoeff r * (k+1)^specDegree r * (2^k)^6 := by
    refine (tickets r i H).trans ?_
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))
        (Nat.pow_le_pow_right (by positivity) (by decide))
  unfold SizeAt Record
  rw [Fintype.card_sum,Fintype.card_sigma,coeff,add_mul,add_mul]
  refine Nat.add_le_add ?_ (routes r H)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  simp only [k,mul_assoc]

lemma describe (a : Record r H) :
    Fintype.card H.verts ≤ H.edgeSet.ncard + 1 ∧
      ∃ D : Trees H.verts, ∃ l : Start.Listing H.verts r.g,
        Start.recover (V:=Fin N) ⟨_,D,l⟩ = H.edgeSet := by
  rcases a with ⟨i,a⟩ | a
  · exact ⟨tree_size a.span a.tree,⟨a.q.tree,a.tree⟩,a.listing⟩
  exact ⟨tree_size a.span a.tree,⟨a.q.tree,a.tree⟩,a.listing⟩

/-- The edge count and a usable record exclude isolated extra vertices. -/
def hosts (r : Coordinates.Range) (N k : ℕ) (S : Set (Fin N)) : Finset (Full N) :=
  Finset.univ.filter fun H => H.verts = S ∧ H.edgeSet.ncard = k ∧ Nonempty (Record r H)

lemma hosts_size {S : Set (Fin N)} (h : H ∈ hosts r N k S) :
    Fintype.card S ≤ k+1 := by
  obtain ⟨v,e,p⟩ := (Finset.mem_filter.mp h).2
  rw [← v,← e]
  exact (describe p.some).1

end
end CoulombR12.ChoiceCount
