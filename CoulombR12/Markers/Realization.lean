import CoulombR12.Markers.Small
import CoulombR12.Markers.Scale

/-! A smooth asymmetric solution beyond the directional criterion for every positive duration. -/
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

open CoulombR3.Section4.Units (changeInitial clock_density)

theorem precursor :
    ∃ T : ℝ, 0 < T ∧ ∃ J : Initial, Asymmetric J.p ∧ ∃ Q : Density T,
      Q.f 0 = J.p ∧ Critical.Gap Q ∧ Directional.Negative Q T := by
  obtain ⟨T,tp,I,h,P,e,n⟩ := RadialExample.reference
  obtain ⟨R,k⟩ := perturb I
  obtain ⟨δ,p,m⟩ := Dependence.example_open P tp.le R (by rwa [e]) n
  obtain ⟨J,g,l,a⟩ := k δ p
  exact ⟨T,tp,J,a,m (Warm.ofInitial J) g (by rw [e];exact l)⟩

/-- All durations, full phase space, no positive minimum time lag. -/
theorem example_negative (sp : 0 < S) :
    ∃ I : Initial, Asymmetric I.p ∧ ∃ P : Density S,
      P.f 0 = I.p ∧ IntervalChange.Beyond P := by
  obtain ⟨T,tp,J,h,Q,e,k,n⟩ := precursor
  obtain ⟨b,bp,P,g,u⟩ := IntervalChange.scaled_example Q tp k n sp
  let I := changeInitial J (show 0 < (b^2)⁻¹ by positivity) bp
  have a : I.p = CoulombR3.Section4.Units.density b J.p := clock_density bp _
  rw [e,← a] at g
  exact ⟨I,by rw [a]; exact h.scale J.smooth.continuous.measurable bp,P,g,u⟩

end
end CoulombR12.Markers
