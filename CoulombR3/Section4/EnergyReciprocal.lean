import CoulombR3.Section4.EnergyDensity
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


/-- A first zero would contradict the absolutely continuous primitive of the
derivative of the reciprocal. No lower bound on pair distance is assumed. -/
lemma reciprocal_FTC {r g : ℝ → ℝ} (ht : 0 ≤ t) (cr : ContinuousOn r (Icc 0 t))
    (nz : r 0 ≠ 0) (i : IntervalIntegrable g volume 0 t)
    (d : ∀ u ∈ Ioo 0 t, r u ≠ 0 → HasDerivAt (fun v => (r v)⁻¹) (g u) u) :
    (r t)⁻¹ - (r 0)⁻¹ = ∫ u in (0:ℝ)..t, g u := by
  have id (v : ℝ) (hv : v ∈ Icc 0 t) (n : ∀ u ∈ Icc 0 v, r u ≠ 0) :
      (r v)⁻¹ - (r 0)⁻¹ = ∫ u in (0:ℝ)..v, g u := by
    have b : Icc 0 v ⊆ Icc 0 t := Icc_subset_Icc_right hv.2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
      ((cr.mono b).inv₀ n) (fun u hu => d u ⟨hu.1,hu.2.trans_le hv.2⟩
        (n u (Ioo_subset_Icc_self hu))) (i.mono_set (by rw [uIcc_of_le ht,uIcc_of_le hv.1];exact b))).symm
  apply id t ⟨ht,le_rfl⟩
  intro u hu eq
  have closed : IsClosed {s ∈ Icc 0 t | r s = 0} := isClosed_Icc.isClosed_eq cr continuousOn_const
  obtain ⟨b,⟨hb,eb⟩,first⟩ := (isCompact_Icc.of_isClosed_subset closed
    (show {s ∈ Icc 0 t | r s = 0} ⊆ Icc 0 t from fun _ h => h.1)).exists_isLeast ⟨u,hu,eq⟩
  have bp : 0 < b := hb.1.lt_of_ne (fun e => nz (e.symm ▸ eb))
  let w s := (∫ v in (0:ℝ)..s, g v) + (r 0)⁻¹
  have cg := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  rw [uIcc_of_le ht] at cg
  have h : IsClosed {s ∈ Icc 0 t | r s * w s = 1} :=
    isClosed_Icc.isClosed_eq (cr.mul (cg.add continuousOn_const)) continuousOn_const
  have sub : closure (Ico 0 b) ⊆ {s ∈ Icc 0 t | r s * w s = 1} := by
    apply h.closure_subset_iff.mpr
    intro v hv
    have l : v ∈ Icc 0 t := ⟨hv.1,hv.2.le.trans hb.2⟩
    have n : ∀ u ∈ Icc 0 v, r u ≠ 0 := fun u j e =>
      (j.2.trans_lt hv.2).not_ge (first ⟨⟨j.1,j.2.trans l.2⟩,e⟩)
    exact ⟨l,by rw [show w v = (r v)⁻¹ from (sub_eq_iff_eq_add.mp (id v l n)).symm,
      mul_inv_cancel₀ (n v ⟨hv.1,le_rfl⟩)]⟩
  rw [closure_Ico bp.ne] at sub
  have e := (sub (right_mem_Icc.mpr bp.le)).2
  simp [eb] at e

lemma reciprocal {d : ℝ → R3} {v : R3}
    (h : HasDerivAt d v t) (a : ‖d t‖ ≠ 0) :
    HasDerivAt (fun u => ‖d u‖⁻¹) (-⟪v,coulombK (d t)⟫) t := by
  have k := (Real.hasDerivAt_sqrt (pow_ne_zero 2 a)).comp t h.norm_sq
  rw [show (Real.sqrt ∘ fun u => ‖d u‖^2) = fun u => ‖d u‖ from
    funext fun u => Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at k
  refine (k.inv a).congr_deriv ?_
  rw [coulombK,real_inner_smul_right,real_inner_comm]
  field_simp

end
end CoulombR3.Section4.Energy
