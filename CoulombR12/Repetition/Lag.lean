import CoulombR12.Repetition.Peel

/-! Multicentre form of eq:lagword. A cell is removed from the unused set exactly once. The order of the retained times is unchanged. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Repetition
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
variable {V : Type*} {E : Type*} {J : ℕ} {s : ℝ}
namespace Cells
variable (c : Cells E J)

theorem lag :
    ∀ (L : List (ℝ × E × Bool)) (F : Finset (E × Fin J)),
      (L.map Prod.fst).Pairwise (· ≤ ·) →
      (∀ p ∈ L, p.2.2 = false → c.key p ∈ F) →
      (∀ p ∈ L, p.2.2 = false → ∃ q ∈ L, q.2.1 = p.2.1 ∧ q.2.2 = true ∧
        |q.1 - c.pivot p.2.1| ≤ |p.1 - c.pivot p.2.1|) →
      orderedGapProd (L.map Prod.fst) ≤
        orderedGapProd ((L.filter fun p => p.2.2).map Prod.fst) * c.charge F *
          ((L.filter fun p => !p.2.2).map fun p => 2 * c.radius p.2.1 p.1).prod := by
  intro L
  induction hn : (L.filter fun p => !p.2.2).length generalizing L with
  | zero =>
    intro F _ _ _
    have hall : ∀ p ∈ L, p.2.2 = true := by
      intro p hp
      by_contra hfalse
      have hf : (!p.2.2) = true := by cases h : p.2.2 <;> simp_all
      have hmem : p ∈ L.filter (fun p => !p.2.2) := List.mem_filter.mpr ⟨hp, hf⟩
      have hpos : 0 < (L.filter fun p => !p.2.2).length := List.length_pos_of_mem hmem
      omega
    have hflt_t : L.filter (fun p => p.2.2) = L := List.filter_eq_self.mpr hall
    have hflt_f : L.filter (fun p => !p.2.2) = [] := List.eq_nil_of_length_eq_zero hn
    rw [hflt_t, hflt_f]
    simp only [List.map_nil,List.prod_nil,mul_one]
    exact le_mul_of_one_le_right (orderedGapProd_nonneg _) (c.one_le F)
  | succ k ih =>
    intro F hsort avail hnear
    have hne : (L.filter fun p => !p.2.2) ≠ [] := by
      intro hnil; simp [hnil] at hn
    have nonemp : (L.filter fun p => !p.2.2).toFinset.Nonempty := by
      obtain ⟨p,h⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨p,List.mem_toFinset.mpr h⟩
    obtain ⟨p,hp,maxi⟩ := Finset.exists_max_image _ c.deviation nonemp
    have hp_flt := List.mem_toFinset.mp hp
    have hp_mem : p ∈ L := (List.mem_filter.mp hp_flt).1
    have hp_false : p.2.2 = false := by
      have h := (List.mem_filter.mp hp_flt).2
      cases hb : p.2.2 <;> simp_all
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hp_mem
    -- Witness `q ∈ A ++ B` with `q.2.2 = true` and `|q.1 - c.pivot p.2.1| ≤ |p.1 - c.pivot p.2.1|`
    obtain ⟨q, hq_mem, hq_e, hq_true, hq_near⟩ := hnear p (by simp) hp_false
    have hq_AB : q ∈ A ++ B := by
      simp only [List.mem_append, List.mem_cons] at hq_mem ⊢
      rcases hq_mem with hA | rfl | hB
      · exact Or.inl hA
      · rw [hp_false] at hq_true; exact absurd hq_true (by decide)
      · exact Or.inr hB
    have sub : (A ++ B).Sublist (A ++ p :: B) := List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
    obtain ⟨G,a,vg,pa,eq,step⟩ := c.peel A B p F hsort (avail _ (by simp) hp_false)
      (fun _ m => avail _ (sub.subset m)) (fun z m n => maxi z
        (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨sub.subset m,by simp [n]⟩))) ⟨q,hq_AB,hq_near⟩
    -- Apply IH to `A ++ B`
    have hlen_AB : ((A ++ B).filter fun r => !r.2.2).length = k := by
      simp only [List.filter_append, List.filter_cons, hp_false, Bool.not_false, ↓reduceIte,
        List.length_append, List.length_cons] at hn ⊢
      omega
    have hsort_AB : ((A ++ B).map Prod.fst).Pairwise (· ≤ ·) := by
      have hsub : ((A ++ B).map Prod.fst).Sublist ((A ++ p :: B).map Prod.fst) := by
        simp only [List.map_append, List.map_cons]
        exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
      exact hsort.sublist hsub
    have hnear_AB : ∀ r ∈ A ++ B, r.2.2 = false →
        ∃ q' ∈ A ++ B, q'.2.1 = r.2.1 ∧ q'.2.2 = true ∧ |q'.1 - c.pivot r.2.1| ≤ |r.1 - c.pivot r.2.1| := by
      intro r hr hr_false
      have hr_full : r ∈ A ++ p :: B := by
        simp only [List.mem_append, List.mem_cons] at hr ⊢
        tauto
      obtain ⟨q', hq'_mem, hq'_e, hq'_true, hq'_near⟩ := hnear r hr_full hr_false
      refine ⟨q', ?_, hq'_e, hq'_true, hq'_near⟩
      simp only [List.mem_append, List.mem_cons] at hq'_mem ⊢
      rcases hq'_mem with hA | rfl | hB
      · exact Or.inl hA
      · rw [hp_false] at hq'_true; exact absurd hq'_true (by decide)
      · exact Or.inr hB
    have hih := ih (A ++ B) hlen_AB G hsort_AB vg hnear_AB
    -- Relate the `filter`s on `A ++ p :: B` and `A ++ B`
    have hflt_t_eq : (A ++ p :: B).filter (fun r => r.2.2) = (A ++ B).filter (fun r => r.2.2) := by
      simp [List.filter_append, hp_false]
    have hflt_f_prod :
        (((A ++ p :: B).filter fun r => !r.2.2).map fun r => 2 * c.radius r.2.1 r.1).prod =
        2 * c.radius p.2.1 p.1 *
          (((A ++ B).filter fun r => !r.2.2).map fun r => 2 * c.radius r.2.1 r.1).prod := by
      simp only [List.filter_append, List.filter_cons, hp_false, Bool.not_false, ↓reduceIte,
        List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      ring
    rw [hflt_t_eq,hflt_f_prod,eq]
    have m := mul_le_mul_of_nonneg_left hih (show 0 ≤ 2*(a*c.radius p.2.1 p.1) by
      positivity [c.nonneg p.2.1 p.1])
    exact step.trans (m.trans_eq (by ring))

end Cells

end
end CoulombR12.Repetition
