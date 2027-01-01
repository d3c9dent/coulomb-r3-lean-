import CoulombR12.ConjugateDetails.Euler

/-! Secant estimates in each of the two independent translation parameters, without linearizing the phase displacements. -/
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

def vary (F : FlowData a T) (s t : ℝ) (x : PhasePoint) (i j : R3) :=
  (shift F s t (i,j) x).1

lemma relative (F : FlowData a T) (s t : ℝ) (x z w : PhasePoint) :
    coast F s (place F s ((change F t).symm x) z) -
    coast F s (place F s ((change F t).symm x) w) = z - w := by
  rw [pin,pin,add_sub_add_left_eq_sub]

lemma read (F : FlowData a T) (s t : ℝ) (x z : PhasePoint) :
    coast F t (place F s ((change F t).symm x) z) = shift F s t z x := by
  rw [←position,cancel]

lemma diff_space (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x : PhasePoint) (j : R3) :
    Differentiable ℝ (fun i => vary F s t x i j) := by
  have d : Differentiable ℝ (fun i : R3 => between F s t x + (i,j)) := by fun_prop
  exact ((maps F ht hs).1.comp d).fst

lemma diff_speed (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x : PhasePoint) (i : R3) :
    Differentiable ℝ (fun j => vary F s t x i j) := by
  have d : Differentiable ℝ (fun j : R3 => between F s t x + (i,j)) := by fun_prop
  exact ((maps F ht hs).1.comp d).fst

lemma param_space (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x : PhasePoint) (i k j : R3) :
    ‖(vary F s t x i j-i)-(vary F s t x k j-k)‖ ≤ F.M*gain F*|t-s|^2*‖i-k‖ := by
  have e := ballistic F hs ht (place F s ((change F t).symm x) (i,j))
    (place F s ((change F t).symm x) (k,j))
  rw [relative,read,read] at e
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,smul_zero,sub_zero,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _)] at e
  rw [sub_sub_sub_comm]
  exact e.trans_eq (by ring)

lemma param_speed (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x : PhasePoint) (i j k : R3) :
    ‖(vary F s t x i j-(t-s) • j)-(vary F s t x i k-(t-s) • k)‖ ≤
      F.M*gain F*|t-s|^3*‖j-k‖ := by
  have e := cubic F hs ht (place F s ((change F t).symm x) (i,j))
    (place F s ((change F t).symm x) (i,k)) (by rw [relative,Prod.fst_sub];simp)
  rw [relative,read,read] at e
  simp only [Prod.fst_sub,Prod.snd_sub,sub_self,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _)] at e
  rw [sub_sub_sub_comm,←smul_sub]
  exact e.trans_eq (by ring)

end
end CoulombR12.ConjugateDetails
