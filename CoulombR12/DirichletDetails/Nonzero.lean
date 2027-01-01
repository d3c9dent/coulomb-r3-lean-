import CoulombR12.DirichletDetails.Primitive

/-! A continuous zero-trace test is nonzero on the interval precisely when its kinetic integral is positive. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.DirichletDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped Interval RealInnerProductSpace
open Directional
variable {a b t T : ℝ} {y u : ℝ → R3} {P : Density T} {Q : Tower.First T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.J selfField

theorem kinetic_eq (tn : 0 ≤ T) (i : IntervalIntegrable u volume 0 T) :
    kinetic (deriv (path u)) T = kinetic u T := by
  apply intervalIntegral.integral_congr_ae_restrict
  have r : Ι (0:ℝ) T ⊆ Icc 0 T := by rw [uIoc_of_le tn];exact Ioc_subset_Icc_self
  filter_upwards [ae_restrict_of_ae_restrict_of_subset r (derivative i tn)] with t ht
  rw [ht]

theorem nonzero (tn : 0 ≤ T) (h : Dirichlet T y) :
    (∃ t ∈ Icc 0 T, y t ≠ 0) ↔ 0 < kinetic (deriv y) T := by
  constructor
  · rintro ⟨t,ht,ne⟩
    obtain ⟨sq,eq⟩ := reconstruct tn h
    have k := energy_bound sq.toSquare ht
    rw [eq ht] at k
    exact pos_of_mul_pos_right ((pow_pos (norm_pos_iff.mpr ne) 2).trans_le k) tn
  intro hp
  by_contra! z
  have d : deriv y =ᵐ[volume.restrict (Icc 0 T)] (fun _ => 0) := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have e : y =ᶠ[𝓝 t] (fun _ => (0 : R3)) :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 T from isOpen_Ioo.mem_nhds ht).mono fun s hs => z s (Ioo_subset_Icc_self hs)
    rw [e.deriv_eq,deriv_const']
  have c : kinetic (deriv y) T = ∫ _ in (0:ℝ)..T, (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae_restrict
    have r : Ι (0:ℝ) T ⊆ Icc 0 T := by rw [uIoc_of_le tn];exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_of_ae_restrict_of_subset r d] with t ht
    simp [ht]
  simp [c] at hp

end
end CoulombR12.DirichletDetails
