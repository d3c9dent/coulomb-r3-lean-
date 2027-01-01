import CoulombR12.StampJoin.Card
import CoulombR12.StampJoin.Deficit

/-! Identifications of pruned vertices and insertions of saved edges. -/
open Set
open scoped BigOperators Classical Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampJoin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m d : ℕ}
variable {H P Q : StampedSubgraph G (Fin m)}

/-- Identifying the shared vertices costs at most two per vertex. -/
theorem cost (p : P ≤ H) (q : Q ≤ H)
    (s : (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d) :
    (∑ v, deficit P v) + (∑ v, deficit Q v) ≤ (∑ v, deficit H v) + 2*(d:ℝ) := by
  let A := (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset
  have h (v : V) : deficit P v + deficit Q v ≤ deficit H v + if v ∈ A then 2 else 0 := by
    split
    · exact add_le_add (monotone p v) (bound Q v)
    · rename_i hv
      rw [add_zero]
      by_cases a : v ∈ P.sub.verts
      · have z : v ∉ Q.sub.verts := fun h => hv ((Set.Finite.mem_toFinset _).mpr ⟨a,h⟩)
        rw [off v z,add_zero]
        exact monotone p v
      rw [off v a,zero_add]
      exact monotone q v
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => h v)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter] at b
  have e : Finset.univ.filter (fun v => v ∈ A) = A := by ext; simp
  rw [e,Finset.sum_const,nsmul_eq_mul,mul_comm] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show A.card ≤ d from s)) (by norm_num)))

theorem balance (H : StampedSubgraph G (Fin m)) :
    (∑ v, deficit H v) = 2 * (core H).card - stampVariation H := by
  simp only [deficit,Finset.sum_sub_distrib,incidences,stampVariation]

/-- The sharper 18d bound stated in the proof of l:join. -/
theorem excess (p : P ≤ H) (q : Q ≤ H)
    (u : edgeFinset H = edgeFinset P ∪ edgeFinset Q)
    (s : (Set.toFinite (P.sub.verts ∩ Q.sub.verts)).toFinset.card ≤ d) :
    stampVariation H - stampVariation P - stampVariation Q ≤ 18*(d:ℝ) := by
  have a := cost p q s
  rw [balance,balance,balance] at a
  have b : ((core H).card:ℝ) ≤ (core P).card + (core Q).card + 8*(d:ℝ) := by
    exact_mod_cast core_card p q u s
  linarith

end
end CoulombR12.StampJoin
