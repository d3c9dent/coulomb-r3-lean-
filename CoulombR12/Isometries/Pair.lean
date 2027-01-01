import CoulombR12.Returns.Motion
import CoulombR12.Classical.Upgrade
import CoulombR3.Section2.TowerClassical

/-! Orthogonal changes of variables for the density, field and spatial marginal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Isometries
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
variable {U V : R3 ≃ₗᵢ[ℝ] R3} {I : Initial} {p : PhasePoint → ℝ}
set_option synthInstance.maxSize 8192

def pair (U V : R3 ≃ₗᵢ[ℝ] R3) : PhasePoint ≃L[ℝ] PhasePoint :=
  U.toContinuousLinearEquiv.prodCongr V.toContinuousLinearEquiv

lemma act (U V : R3 ≃ₗᵢ[ℝ] R3) (z : PhasePoint) :
    pair U V z = (U z.1,V z.2) := rfl

lemma norm (U V : R3 ≃ₗᵢ[ℝ] R3) (z : PhasePoint) : ‖pair U V z‖ = ‖z‖ := by
  simp only [act,Prod.norm_def,LinearIsometryEquiv.norm_map]

lemma preserves (U V : R3 ≃ₗᵢ[ℝ] R3) : MeasurePreserving (pair U V) volume volume := by
  rw [Measure.volume_eq_prod]
  exact U.measurePreserving.prod V.measurePreserving

lemma law (U V : R3 ≃ₗᵢ[ℝ] R3) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : PhasePoint → E) : ∫ z, g (pair U V z) = ∫ z, g z :=
  (preserves U V).integral_comp (pair U V).toHomeomorph.measurableEmbedding g

lemma kernel (U : R3 ≃ₗᵢ[ℝ] R3) (x : R3) : U (coulombK x) = coulombK (U x) := by
  rw [coulombK,coulombK,map_smul,LinearIsometryEquiv.norm_map]

lemma field (U V : R3 ≃ₗᵢ[ℝ] R3) {f g : ℝ → PhasePoint → ℝ}
    (e : ∀ z, g s z = f t (pair U V z)) (x : R3) :
    U (selfField g s x) = selfField f t (U x) := by
  rw [selfField,selfField,← law U V (fun z => f t z • coulombK (U x-z.1))]
  refine (U.toLinearIsometry.integral_comp_comm (fun z => g s z • coulombK (x-z.1))).symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change U (g s z • coulombK (x-z.1)) = _
  rw [map_smul,kernel,map_sub,e z]
  rfl

lemma spatial (U V : R3 ≃ₗᵢ[ℝ] R3) (p : PhasePoint → ℝ) (x : R3) :
    rho (p ∘ pair U V) x = rho p (U x) :=
  V.measurePreserving.integral_comp V.toHomeomorph.measurableEmbedding (fun w => p (U x,w))

def Invariant (p : PhasePoint → ℝ) :=
  ∀ U : R3 ≃ₗᵢ[ℝ] R3, ∀ z, p (pair U U z) = p z

end
end CoulombR12.Isometries
