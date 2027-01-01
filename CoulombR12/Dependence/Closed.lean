import CoulombR12.Dependence.Convolution

/-! Closed time slices and uniform time continuity on all of space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma closed (P : Density T) (Q : Density S) (le : S ≤ T) (c : Continuous θ) :
    IsClosed ({s | Close P Q s (θ s)} ∩ Icc 0 S) := by
  let a (x : R3) := {s : Icc 0 S | ‖field P Q s x‖ ≤ θ s}
  let b (x : R3) := {s : Icc 0 S | ‖Q.J s x - P.J s x‖ ≤ θ s}
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right le
  have k (x : R3) : Continuous (fun s : Icc 0 S => ((s:ℝ),x)) :=
    continuous_subtypeVal.prodMk continuous_const
  have l (x : R3) : IsClosed (a x) :=
    isClosed_le (((Q.ce.comp_continuous (k x) (fun s => ⟨s.property,trivial⟩)).sub
      (P.ce.comp_continuous (k x) (fun s => ⟨i s.property,trivial⟩))).norm) (c.comp continuous_subtypeVal)
  have d (x : R3) : IsClosed (b x) :=
    isClosed_le (((Q.cj.comp_continuous (k x) (fun s => ⟨s.property,trivial⟩)).sub
      (P.cj.comp_continuous (k x) (fun s => ⟨i s.property,trivial⟩))).norm) (c.comp continuous_subtypeVal)
  have e : {s | Close P Q s (θ s)} ∩ Icc 0 S =
      (Subtype.val : Icc 0 S → ℝ) '' ((⋂ x, a x) ∩ (⋂ x, b x)) := by
    ext r
    constructor
    · rintro ⟨h,t⟩
      exact ⟨⟨r,t⟩,⟨mem_iInter.mpr h.value,mem_iInter.mpr h.deriv⟩,rfl⟩
    · rintro ⟨s,⟨h,g⟩,rfl⟩
      exact ⟨⟨mem_iInter.mp h,mem_iInter.mp g⟩,s.property⟩
  rw [e]
  exact (((isClosed_iInter l).inter (isClosed_iInter d)).isCompact.image continuous_subtypeVal).isClosed

lemma uniform (P : Density T) (ep : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, dist s t < δ →
      (∀ x, ‖selfField P.f s x - selfField P.f t x‖ ≤ ε) ∧
      ∀ x, ‖P.J s x - P.J t x‖ ≤ ε := by
  obtain ⟨a,b,e⟩ := Directional.conv_uniform P.jet scalarK ep
  obtain ⟨r,d,h⟩ := Directional.conv_uniform P.jetD (liftK scalarK) ep
  refine ⟨min a r,lt_min b d,fun t ht s hs l => ?_⟩
  rw [selfField_eq,Density.J]
  exact ⟨e s hs t ht (lt_min_iff.mp l).1,h s hs t ht (lt_min_iff.mp l).2⟩

end
end CoulombR12.Dependence
