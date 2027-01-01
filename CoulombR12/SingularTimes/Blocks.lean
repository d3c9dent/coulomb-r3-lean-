import CoulombR12.SingularTimes.Unshifted

/-! The full phase derivative and its four blocks, with the lower right block identified on the actual unshifted leg. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

open Exceptional Returns

def left (P : Density T) (a t : ℝ) (z : PhasePoint) : Mat :=
  (ContinuousLinearMap.snd ℝ R3 R3).comp ((dFlow P a t z).comp (ContinuousLinearMap.inl ℝ R3 R3))

def right (P : Density T) (a t : ℝ) (z : PhasePoint) : Mat :=
  (ContinuousLinearMap.snd ℝ R3 R3).comp ((dFlow P a t z).comp (ContinuousLinearMap.inr ℝ R3 R3))

theorem blocks (P : Density T) (a t : ℝ) (z : PhasePoint) (x v : R3) :
    dFlow P a t z (x,v) = (blockA P a t z x + blockB P a t z v,
      left P a t z x + right P a t z v) := by
  have e : (x,v) = ((x,0) : PhasePoint) + (0,v) := by simp
  rw [e,map_add]
  rfl

lemma right_speed (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x v : R3) :
    right P a t (x,v) = speed (single P 0 ha x) v t := by
  have h : HasFDerivAt (fun u : R3 => (x,u)) (ContinuousLinearMap.inr ℝ R3 R3) v :=
    (hasFDerivAt_const (𝕜:=ℝ) x v).prodMk (hasFDerivAt_id v)
  have y := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp v
    ((dFlow_deriv P ha ht (x,v)).comp v h)
  have e (u : R3) : (single P 0 ha x).bridgePhase u = (x,u) := by
    change ((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).atPhase
      (x,0+u) a + 0 = _
    rw [((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).initial ha,
      add_zero,zero_add]
  have eq : (fun u => ((single P 0 ha x).parent u t).2) =
      (fun u => (P.move a t (x,u)).2) := by
    funext u
    unfold RoughActualCut.parent
    rw [e,P.move_eq ha ht]
    rfl
  unfold speed
  rw [eq]
  exact y.fderiv.symm

end
end CoulombR12.SingularTimes
