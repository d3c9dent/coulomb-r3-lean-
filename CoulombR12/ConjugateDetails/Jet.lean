import CoulombR12.ConjugateDetails.Parameter

/-! Both position blocks of the Fréchet derivative, with the signed linear term in the velocity block and the second and third order errors. -/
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

lemma perturbation (f : R3 → R3) (B : R3 →L[ℝ] R3) (d : Differentiable ℝ f)
    (nn : 0 ≤ C) (b : ∀ i j, ‖(f i-B i)-(f j-B j)‖ ≤ C*‖i-j‖) (x : R3) :
    ‖fderiv ℝ f x-B‖ ≤ C := by
  have l : LipschitzWith ⟨C,nn⟩ (fun y => f y - B y) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm,dist_eq_norm];exact b y z
  rw [← ((d x).hasFDerivAt.sub (B.hasFDerivAt)).fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (x₀:=x) l

theorem jet (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (x : PhasePoint) (i j : R3) :
    ‖fderiv ℝ (fun u => vary F s t x u j) i - ContinuousLinearMap.id ℝ R3‖ ≤
      F.M*gain F*|t-s|^2 ∧
    ‖fderiv ℝ (fun v => vary F s t x i v) j - (t-s) • ContinuousLinearMap.id ℝ R3‖ ≤
      F.M*gain F*|t-s|^3 := by
  have m : 0 ≤ F.M := F.pos
  have g := gp F
  constructor
  · apply perturbation (fun u => vary F s t x u j) (ContinuousLinearMap.id ℝ R3)
      (diff_space F hs ht x j) (by positivity)
    intro y z
    simp only [ContinuousLinearMap.id_apply]
    exact param_space F hs ht x y z j
  apply perturbation (fun v => vary F s t x i v) ((t-s) • ContinuousLinearMap.id ℝ R3)
    (diff_speed F hs ht x i) (by positivity)
  intro y z
  have ids (u : R3) : ((t-s) • ContinuousLinearMap.id ℝ R3) u = (t-s) • u := rfl
  rw [ids,ids]
  exact param_speed F hs ht x i y z

end
end CoulombR12.ConjugateDetails
