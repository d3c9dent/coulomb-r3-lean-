import CoulombR12.JacobianDetails.Superposition

/-! An a priori column bound on the entire system, including the exterior labels. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.JacobiDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Section2.Particles Diagonal Orbit Coordinates
set_option synthInstance.maxSize 8192
variable {n : ℕ} {P Q : GroupSystem n} {V : Set (Fin n)}

open JacobianDetails
variable {a : ℝ} {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V}

theorem columns (fit : L.Fits a) (ha : 0 ≤ a) (A : Path a (Op (State n))) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u, L.off a u → ∀ i x, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
      ‖L.column ha A u i x t‖ ≤ Y := by
  obtain ⟨C,hC,e⟩ := compact_max isCompact_Icc ((evo_cont ha A).continuousOn (s:=Icc 0 a))
  obtain ⟨K,hK,g⟩ := compact_max isCompact_Icc ((back_cont ha A).continuousOn (s:=Icc 0 a))
  let M := ∑ j, ‖L.row j‖
  have m : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C*K + C*(‖undo (L.matrix ha A)‖*(M*(C*K))),by positivity,?_⟩
  intro u hu i x hx t ht
  let y := fire i x
  have one : ‖y‖ ≤ 1 := (norm_fire i x).trans hx
  have l (r : ℝ) (hr : r ∈ Icc 0 a) : ‖kick ha A r u y‖ ≤ C*K := by
    rw [kick]
    split
    · exact ((evolution ha A r).le_of_opNorm_le (e _ hr) (back ha A u y)).trans
        (mul_le_mul_of_nonneg_left (((back ha A u).le_of_opNorm_le
          (g _ (Ioo_subset_Icc_self hu.1)) y).trans (mul_le_of_le_one_right hK one)) hC)
    · simp [mul_nonneg hC hK]
  have j0 : ‖L.source ha A u y‖ ≤ M*(C*K) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro v
    have le : ‖L.row v‖ ≤ M :=
      Finset.single_le_sum (fun j _ => norm_nonneg (L.row j)) (Finset.mem_univ v)
    exact ((L.row v).le_of_opNorm_le le _).trans (mul_le_mul_of_nonneg_left
      (l (L.anchor v) ⟨le_max_right _ _,fit v⟩) m)
  unfold Layout.column
  rw [Layout.green,sub_apply]
  apply (norm_sub_le ..).trans
  refine add_le_add (l t ht) ?_
  apply ((evolution ha A t).le_of_opNorm_le (e t ht) (put V (L.adjust ha A u y))).trans
  apply mul_le_mul_of_nonneg_left _ hC
  exact (norm_put _).trans (((undo (L.matrix ha A)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left j0 (norm_nonneg _)))

end
end CoulombR12.JacobiDetails
