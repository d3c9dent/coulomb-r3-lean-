import CoulombR12.Dependence.Path

/-! The Duhamel formula for the difference, including the initial and final times. -/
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

lemma cont (P : Density T) (Q : Density S) (le : S ≤ T) (t : ℝ) (z : PhasePoint) :
    ContinuousOn (along P Q t z) (Icc 0 S) := by
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right le
  have d : ContinuousOn (fun s => P.phaseD s (Q.move t s z)) (Icc 0 S) :=
    P.phaseC.comp (continuous_id.prodMk (Q.curve_cont t z)).continuousOn
      (fun _ hs => ⟨i hs,trivial⟩)
  have a : ContinuousOn (fun s => selfField P.f s (Q.move t s z).1) (Icc 0 S) :=
    P.ce.comp (continuous_id.prodMk (Q.curve_cont t z).fst).continuousOn
      (fun _ hs => ⟨i hs,trivial⟩)
  have b : ContinuousOn (fun s => selfField Q.f s (Q.move t s z).1) (Icc 0 S) :=
    (Q.rhs_cont t z).snd
  exact d.clm_apply (continuousOn_const.prodMk (b.sub a))

lemma int (P : Density T) (Q : Density S) (le : S ≤ T) (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    IntervalIntegrable (along P Q t z) volume 0 t :=
  ((cont P Q le t z).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1

theorem duhamel (P : Density T) (Q : Density S) (le : S ≤ T) (ht : t ∈ Icc 0 S)
    (z : PhasePoint) :
    Q.f t z - P.f t z = (Q.f 0 (Q.move t 0 z) - P.f 0 (Q.move t 0 z)) -
      ∫ s in (0:ℝ)..t, along P Q t z s := by
  have c : ContinuousOn (fun s => P.f s (Q.move t s z)) (Icc 0 t) :=
    P.fc.comp (continuous_id.prodMk (Q.curve_cont t z)).continuousOn
      (fun _ hs => ⟨⟨hs.1,hs.2.trans (ht.2.trans le)⟩,trivial⟩)
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c
    (fun s hs => deriv P Q le ht z (s:=s) ⟨hs.1,hs.2.trans_le ht.2⟩) (int P Q le ht z)
  rw [j,Q.move_self ht,Q.move_conserves ht (left_mem_Icc.mpr (ht.1.trans ht.2))]
  ring

end
end CoulombR12.Dependence
