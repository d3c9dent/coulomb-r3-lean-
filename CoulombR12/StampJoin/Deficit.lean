import CoulombR3.Section2.Terminal

/-! Degree minus local stamp variation. This quantity controls identifications. -/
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

/-- The deficit from one per incidence is in [0,2]. Under inclusion
it can only go up. It is exactly two at degree at least three. -/
def deficit (H : StampedSubgraph G (Fin m)) (v : V) : ℝ :=
  ((subNhd (doublePrune H.sub) v).card : ℝ) - vertexVariation H v

theorem many (v : V) (h : 3 ≤ (subNhd (doublePrune H.sub) v).card) :
    deficit H v = 2 := by
  rw [deficit,vertexVariation,ite_eq_left h]
  ring

theorem few (v : V) (h : (subNhd (doublePrune H.sub) v).card < 2) :
    deficit H v = ((subNhd (doublePrune H.sub) v).card : ℝ) := by
  rw [deficit,vertexVariation,ite_eq_right (by omega),ite_eq_right (by omega),sub_zero]

theorem off (v : V) (h : v ∉ H.sub.verts) : deficit H v = 0 := by
  have d := subDeg_eq_zero_of_not_mem (doublePrune H.sub)
    (fun hv => h ((doublePrune_le H.sub).1 hv))
  have z : (subNhd (doublePrune H.sub) v).card = 0 := d
  rw [few v (by omega : (subNhd (doublePrune H.sub) v).card < 2),z,Nat.cast_zero]

theorem pair (v : V) (h : (subNhd (doublePrune H.sub) v).card = 2) :
    1 ≤ deficit H v := by
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp h
  rw [deficit,vertexVariation_eq_pair H ab e,h,Nat.cast_ofNat]
  have r := normStamp_le_one H s(v,a)
  have t := normStamp_le_one H s(v,b)
  have p := normStamp_nonneg H s(v,a)
  have q := normStamp_nonneg H s(v,b)
  exact le_sub_comm.mpr (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem bound (H : StampedSubgraph G (Fin m)) (v : V) : deficit H v ≤ 2 := by
  by_cases b : 3 ≤ (subNhd (doublePrune H.sub) v).card
  · exact (many v b).le
  apply (sub_le_self _ (vertexVariation_nonneg H v)).trans
  exact_mod_cast (show (subNhd (doublePrune H.sub) v).card ≤ 2 by omega)

theorem same (h : P ≤ H) (v : V)
    (e : subNhd (doublePrune P.sub) v = subNhd (doublePrune H.sub) v) :
    deficit P v = deficit H v := by
  have w (x : V) (a : x ∈ subNhd (doublePrune P.sub) v) :
      normStamp P s(v,x) = normStamp H s(v,x) := by
    apply normStamp_eq_of_le h
    exact SimpleGraph.Subgraph.edgeSet_mono (doublePrune_le P.sub) (Finset.mem_filter.mp a).2
  unfold deficit vertexVariation
  rw [← e]
  split_ifs
  · rfl
  · congr 2
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [w i hi,w j hj]
  rfl

theorem monotone (h : P ≤ H) (v : V) : deficit P v ≤ deficit H v := by
  have s := subNhd_subset_of_le (doublePrune_mono h.1) v
  have c := Finset.card_le_card s
  rcases c.eq_or_lt with e|r
  · exact (same h v (Finset.eq_of_subset_of_card_le s e.ge)).le
  by_cases b : 3 ≤ (subNhd (doublePrune H.sub) v).card
  · rw [many v b]
    exact bound _ _
  have u : (subNhd (doublePrune P.sub) v).card < 2 := by omega
  rw [few v u]
  rcases lt_or_eq_of_le (show (subNhd (doublePrune H.sub) v).card ≤ 2 by omega) with l|e
  · rw [few v l]
    exact_mod_cast c
  exact le_trans (by exact_mod_cast (show (subNhd (doublePrune P.sub) v).card ≤ 1 by omega))
    (pair v e)

end
end CoulombR12.StampJoin
