import CoulombR12.ShortBranch.Advance
import CoulombR12.Exceptional.Derivative

/-! Two-time unforced phase diffeomorphisms at arbitrary signed observation times, including shear across zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ConjugateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleVisit (coast gain gp travel_bound)
open ShortBranch (change place pin)
open ShortFlow (Step rate rate_nn)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t p q C L D : ℝ} {F : FlowData a T} {x y z w : PhasePoint}

lemma differentiable_forward (F : FlowData a T) (ht : t ∈ Icc (-a) T) :
    Differentiable ℝ (coast F t) := by
  rcases lt_or_ge t 0 with u|u
  · rw [coast,CycleLocal.drift _ _ u]
    unfold Background.shear
    fun_prop
  rw [CycleVisit.pos F u]
  exact fun x => (Exceptional.dFlow_deriv _ F.origin ⟨u,ht.2⟩ x).differentiableAt

lemma inverse (F : FlowData a T) (ht : t ∈ Icc (-a) T) :
    Differentiable ℝ (change F t).symm ∧
    MeasurePreserving (change F t).symm volume volume := by
  have e (f : PhasePoint → PhasePoint) (m : ∀ x, coast F t (f x) = x) :
      (⇑(change F t).symm) = f := funext fun x => (change F t).injective
        (((change F t).apply_symm_apply x).trans (m x).symm)
  rcases lt_or_ge t 0 with u|u
  · rw [e (Background.shear (-t)) (by intro x;rw [coast,CycleLocal.drift _ _ u]
                                      simp [Background.shear])]
    refine ⟨?_,Background.shear_volume _⟩
    unfold Background.shear
    fun_prop
  have bt : t ∈ Icc 0 T := ⟨u,ht.2⟩
  rw [e (F.toDensity.move t 0) (by rw [CycleVisit.pos F u];exact F.toDensity.inverse_move bt F.origin)]
  exact ⟨fun x => (Exceptional.dFlow_deriv _ bt F.origin x).differentiableAt,
    F.toDensity.move_preserves bt F.origin⟩

def between (F : FlowData a T) (t s : ℝ) := coast F t ∘ (change F s).symm

lemma cancel (F : FlowData a T) (t : ℝ) (x : PhasePoint) :
    coast F t ((change F t).symm x) = x := (change F t).apply_symm_apply x

theorem maps (F : FlowData a T) (ht : t ∈ Icc (-a) T) (hs : s ∈ Icc (-a) T) :
    Differentiable ℝ (between F t s) ∧ MeasurePreserving (between F t s) volume volume :=
  ⟨(differentiable_forward F ht).comp (inverse F hs).1,
    (CycleMotion.forward F 0 t).1.comp (inverse F hs).2⟩

end
end CoulombR12.ConjugateDetails
