import CoulombR12.Markers.Realization

/-! The sharper logarithmic return estimate in the example. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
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
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

open Returns IntervalChange

lemma two (P : Density T) (k : 0 < sigma₂ P) : Secants.Global P := by
  have j : BddBelow (values P) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,u,b,v,g,z,rfl⟩
    exact Singular.nn _ _
  intro a ha b hb e z
  rw [← RankTest.matrix_rank P ha hb e.ne']
  apply (Singular.positive _).mp
  refine k.trans_le (csInf_le j ?_)
  exact ⟨a,ha,b,hb,e,z,by rw [RankTest.matrix_eq P ha hb e.ne'];rfl⟩

theorem logarithmic (P : Density T) (ht : 0 ≤ T) (k : 0 < sigma₂ P)
    (R d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      weighted unitWeights P R d 1 r ≤ C * (r^3*(1+|Real.log r|)) := by
  have u := Secants.global_two P (two P k)
  obtain ⟨C,n,b⟩ := Secants.averaged P ht u isClosed_univ R hd
  exact ⟨C,n,fun r hp => (Secants.only_on P MeasurableSet.univ
    (fun _ h => False.elim (h trivial)) R d r).trans (b r hp)⟩

end
end CoulombR12.Markers
