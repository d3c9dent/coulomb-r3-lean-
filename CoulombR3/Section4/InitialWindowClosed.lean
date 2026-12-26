import CoulombR3.Section4.InitialWindowGrowth
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


lemma trial_zero (P : ClassicalDensity T) (ht : 0 ≤ T) (hi : P.f 0 = I.p) :
    Trial I P 0 := by
  constructor
  · intro z hz
    rw [hi] at hz
    exact (speed_bound hz).trans (le_add_of_nonneg_right zero_le_one)
  · intro z
    rw [← (P.phaseDeriv 0 ⟨le_rfl,ht⟩ z).fderiv,hi]
    exact (grad_bound I z).trans (by linarith [grad_pos I])

lemma trial_closed (I : Initial) (P : ClassicalDensity T) :
    IsClosed ({t | Trial I P t} ∩ Icc 0 T) := by
  let a (z : PhasePoint) := {r : Icc 0 T | P.f r z ≠ 0 → ‖z.2‖ ≤ speed I + 1}
  let b (z : PhasePoint) := {r : Icc 0 T | dn (P.phaseD r z) ≤ 2*grad I}
  have va (z) : IsClosed (a z) := by
    by_cases h : ‖z.2‖ ≤ speed I + 1
    · simp [a,h]
    have c : Continuous (fun r : Icc 0 T => P.f r z) :=
      P.fc.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        (fun r => ⟨r.property,trivial⟩)
    simpa only [a,h,imp_false,not_not,ne_eq] using isClosed_eq c (continuous_const (y:=0))
  have vb (z) : IsClosed (b z) := by
    have c : Continuous (fun r : Icc 0 T => P.phaseD r z) :=
      P.phaseC.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        (fun r => ⟨r.property,trivial⟩)
    exact isClosed_le (dn_cont.comp c) continuous_const
  have k := ((isClosed_iInter va).inter (isClosed_iInter vb)).isCompact
  have e : {t | Trial I P t} ∩ Icc 0 T =
      (Subtype.val : Icc 0 T → ℝ) '' ((⋂ z, a z) ∩ (⋂ z, b z)) := by
    ext r
    constructor
    · rintro ⟨h,t⟩
      exact ⟨⟨r,t⟩,⟨mem_iInter.mpr h.support,mem_iInter.mpr h.derivative⟩,rfl⟩
    · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
      exact ⟨⟨mem_iInter.mp h₁,mem_iInter.mp h₂⟩,x.property⟩
  rw [e]
  exact (k.image continuous_subtypeVal).isClosed

end
end CoulombR3.Section4.InitialWindow
