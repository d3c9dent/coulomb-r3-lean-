import CoulombR12.Chords.Charge

/-! R12 eq:cancelA for a retained tree and a designated subgraph of unrestricted internal weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph Sync Reduction Reduction.Blocks CoulombR3.Section3
open FirstEquality (High retained mapped_edges mapped_le mapped_cap)
variable {V : Type} [Fintype V] {G B T D : SimpleGraph V} {w : Sym2 V → ℝ}
    {x M N ζ : ℝ} {H : G.Subgraph} {J : H.coe.Subgraph}
variable [DecidableEq V]
variable {D₀ : SimpleGraph H.verts} {Y : List (Sym2 H.verts)}
    (s : D₀ ≤ H.coe) (tree : D₀.IsTree)
    (res : D₀ ⊓ J.spanningCoe = restoreBridges J.spanningCoe Y)
    (high : High H.coe (D₀ ⊔ J.spanningCoe) (w ∘ embedEdge H) M)

theorem divide {ι : Type} [DecidableEq ι]
    (E_H E_D E_A : Finset ι) (w : ι → ℝ) {bH bA N ζ : ℝ}
    (hb : 0 < bA)
    (hA_sub : E_A ⊆ E_H)
    (hw_pos : ∀ e ∈ E_A, 0 < w e)
    (hcap : bH * (∏ e ∈ E_H \ (E_D ∪ E_A), w e) =
      bA * ∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N^ζ)) :
    (bH * (∏ e ∈ E_H \ E_D, w e)) / (bA * (∏ e ∈ E_A, w e)) =
      (∏ e ∈ E_H \ (E_D ∪ E_A), min (w e) (N ^ ζ)) * (∏ e ∈ E_D ∩ E_A, (w e)⁻¹) := by
  -- Split `E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A)`
  have hA_split : E_A = (E_A \ (E_D ∩ E_A)) ∪ (E_D ∩ E_A) := by
    ext e; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hA_disj : Disjoint (E_A \ (E_D ∩ E_A)) (E_D ∩ E_A) := Finset.sdiff_disjoint
  -- Split `E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A))`
  have hH_split : E_H \ E_D = (E_H \ (E_D ∪ E_A)) ∪ (E_A \ (E_D ∩ E_A)) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ⟨heH, heD⟩
      by_cases heA : e ∈ E_A
      · right; exact ⟨heA, fun h => heD h.1⟩
      · left; exact ⟨heH, fun h => h.elim heD heA⟩
    · rintro (⟨heH, hnot⟩ | ⟨heA, hnot⟩)
      · exact ⟨heH, fun heD => hnot (Or.inl heD)⟩
      · exact ⟨hA_sub heA, fun heD => hnot ⟨heD, heA⟩⟩
  have hH_disj : Disjoint (E_H \ (E_D ∪ E_A)) (E_A \ (E_D ∩ E_A)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at he1 he2
    exact he1.2 (Or.inr he2.1)
  have splitA : (∏ e ∈ E_A, w e) =
      (∏ e ∈ E_A \ (E_D ∩ E_A), w e) * (∏ e ∈ E_D ∩ E_A, w e) := by
    conv_lhs => rw [hA_split,Finset.prod_union hA_disj]
  have a : 0 < ∏ e ∈ E_A \ (E_D ∩ E_A), w e :=
    Finset.prod_pos fun e he => hw_pos e (Finset.mem_sdiff.mp he).1
  have d : 0 < ∏ e ∈ E_D ∩ E_A, w e :=
    Finset.prod_pos fun e he => hw_pos e (Finset.mem_inter.mp he).2
  rw [splitA,hH_split,Finset.prod_union hH_disj,←mul_assoc,hcap,Finset.prod_inv_distrib]
  field_simp

include s tree res in
theorem quotient (p : 0 < N) (b : ∀ e ∈ H.edgeSet, 0 < w e)
    (h : High H.coe (D₀ ⊔ J.spanningCoe) (w ∘ embedEdge H) (N^ζ)) :
    let U := edges (J.map H.hom)
    let S := retained H D₀
    capFactor (N^ζ) w H * (∏ e ∈ edges H \ S, w e) /
      (capFactor (N^ζ) w (J.map H.hom) * (∏ e ∈ U, w e)) =
      (∏ e ∈ edges H \ (S ∪ U), min (w e) (N^ζ)) * ∏ e ∈ S ∩ U, (w e)⁻¹ :=
  divide (edges H) _ _ w (ζ:=ζ) (Real.exp_pos _) (mono_edges (mapped_le J))
    (fun e m => b e ((Set.Finite.mem_toFinset _).mp (mono_edges (mapped_le J) m)))
    (charge s tree res h (Real.rpow_pos_of_pos p _) (fun e m => (b e m).le))

end
end CoulombR12.Chords
