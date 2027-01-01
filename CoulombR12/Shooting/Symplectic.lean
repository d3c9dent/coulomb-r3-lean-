import CoulombR12.Exceptional.Continuity
import CoulombR3.Section2.RoughSymplectic

/-! The tangent of an unforced Vlasov flight, in both time orders. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Shooting
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move

def speed (P : Density T) (a t : ℝ) (z : PhasePoint) :=
  ((ContinuousLinearMap.snd ℝ R3 R3).comp (dFlow P a t z)).comp
    (ContinuousLinearMap.inr ℝ R3 R3)

lemma velocity (P : Density T) (a t : ℝ) (z : PhasePoint) (v : R3) :
    dFlow P a t z (0,v) = (blockB P a t z v,speed P a t z v) := rfl

lemma self (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    dFlow P a a z = ContinuousLinearMap.id ℝ PhasePoint := by
  have e : P.move a a = id := funext (P.move_self ha)
  rw [dFlow,e,fderiv_id]

lemma compose (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    (dFlow P b t (P.move a b z)).comp (dFlow P a b z) = dFlow P a t z := by
  have m : P.move b t ∘ P.move a b = P.move a t := funext (P.move_comp ha hb ht)
  have h := (dFlow_deriv P hb ht (P.move a b z)).comp z (dFlow_deriv P ha hb z)
  rw [m] at h
  exact h.unique (dFlow_deriv P ha ht z)

lemma inverse (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z h : PhasePoint) : dFlow P b a (P.move a b z) (dFlow P a b z h) = h := by
  rw [← ContinuousLinearMap.comp_apply,compose P ha hb ha,self P ha]
  rfl

lemma tangent (P : Density T) (ha : a ∈ Icc 0 T) (z : PhasePoint) :
    let A := Window.canonical P
    let Z := fun t => P.move a t z
    let V := fun t => dFlow P a t z
    ContinuousOn V (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, V t = ContinuousLinearMap.id ℝ PhasePoint +
      ∫ u in a..t, (A.phaseLinear u (Z u)).comp (V u) := by
  obtain ⟨V,h,e,d,_⟩ := (Window.canonical P).flow_variational ha
    (g:=fun _ => 0) integrableOn_zero z
  have eq (t) (ht : t ∈ Icc 0 T) : dFlow P a t z = V t := by
    unfold dFlow
    rw [show P.move a t = fun y => (Window.trajectories P ha).atPhase y t from
      funext (P.move_eq ha ht)]
    exact (d t ht).fderiv
  refine ⟨h.congr eq,?_⟩
  intro t ht
  dsimp only
  rw [eq t ht,e t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  have m := uIcc_subset_Icc ha ht hu
  dsimp only
  rw [P.move_eq ha m,eq u m]
  rfl

theorem symplectic (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z h k : PhasePoint) :
    roughSymplectic (dFlow P a b z h) (dFlow P a b z k) = roughSymplectic h k := by
  obtain ⟨c,e⟩ := tangent P ha z
  refine rough_phase_response_symplectic (Window.canonical P) ha (fun t => P.move a t z)
    (P.curve_cont a z).continuousOn ?_ _ c e b hb h k
  intro t ht u v
  simpa only [Window.canonical,RoughFieldData.extend,ite_eq_left ht] using
    P.sym t ht (P.move a t z).1 u v

end
end CoulombR12.Shooting
