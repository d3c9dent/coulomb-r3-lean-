import CoulombR12.ForceDetails.Forces

/-! Integrability across the hard threshold and exact signed and unsigned costs of the starred field. -/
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

theorem star_int (p : IsPhysicalSystem B S ω s P) (rp : 0 < R) (l : J ⊆ Icc 0 s) (mj : MeasurableSet J)
    (i j : Fin n) :
    IntegrableOn (star P S ω i R j) J volume ∧
    (∫ t in J, ‖star P S ω i R j t‖) = (n:ℝ)⁻¹ *
      probeSingularIntegral (P.x i) (P.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R J 2 ∧
    (∫ t in J, star P S ω i R j t) = (n:ℝ)⁻¹ •
      probeFieldIntegral (P.x i) (P.v i) (fun t => S.Y j t ω) (fun t => S.U j t ω) R J := by
  obtain ⟨x,v,y,u⟩ := paths p le_rfl i j
  let D := {t | probeD R (P.v i) (fun u => S.U j u ω) t ≤ ‖P.x i t - S.Y j t ω‖}
  let M := Icc 0 s ∩ D
  let F := fun t => (n:ℝ)⁻¹ • coulombK (P.x i t - S.Y j t ω)
  have closed : IsClosed M :=
    isClosed_Icc.isClosed_le (continuousOn_probeD rp v u) ((x.sub y).norm)
  have cm : ContinuousOn F M := by
    have d := (x.sub y).mono (show M ⊆ Icc 0 s from inter_subset_left)
    refine ContinuousOn.const_smul (ContinuousOn.smul (M:=ℝ) ((d.norm.pow 3).inv₀ ?_) d) (n:ℝ)⁻¹
    exact fun t h => pow_ne_zero 3 ((probeD_pos rp (P.v i) (fun u => S.U j u ω) t).trans_le h.2).ne'
  have eq : EqOn (star P S ω i R j) (M.indicator F) J := by
    intro t ht
    by_cases h : t ∈ D
    · rw [indicator_of_mem (show t ∈ M from ⟨l ht,h⟩)]
      exact ite_eq_left h
    · rw [indicator_of_notMem (show t ∉ M from fun c => h c.2)]
      exact ite_eq_right h
  have e : J ∩ M = J ∩ D := by
    ext t
    exact ⟨fun w => ⟨w.1,w.2.2⟩,fun w => ⟨w.1,l w.1,w.2⟩⟩
  have ae : star P S ω i R j =ᵐ[volume.restrict J] M.indicator F :=
    Filter.Eventually.mono (ae_restrict_mem mj) (fun _ h => eq h)
  have f : IntegrableOn F M volume := cm.integrableOn_compact (isCompact_Icc.of_isClosed_subset closed inter_subset_left)
  refine ⟨((f.integrable_indicator closed.measurableSet).integrableOn).congr ae.symm,?_,?_⟩
  · have e' : (fun t => ‖star P S ω i R j t‖) =ᵐ[volume.restrict J] fun t => ‖M.indicator F t‖ :=
      ae.mono (fun _ h => congrArg norm h)
    rw [integral_congr_ae e']
    simp only [norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator closed.measurableSet,e]
    simp only [F,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      norm_coulombK,integral_const_mul,probeSingularIntegral,probeRawIntegral,probeR]
    rfl
  · rw [integral_congr_ae ae,setIntegral_indicator closed.measurableSet,e]
    simp only [F,integral_smul,probeFieldIntegral,probeR,D]

end
end CoulombR12.ForceDetails
