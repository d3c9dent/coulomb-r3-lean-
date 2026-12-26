import CoulombR3.Section4.InitialWindowFormula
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


open RoughFieldData Picard.Box

lemma spatial_lip (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x y : R3) :
    ‖selfField P.f t x - selfField P.f t y‖ ≤ P.M * ‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (P.de t ht z).hasFDerivWithinAt) (fun z _ => P.bj t ht z)
    convex_univ (mem_univ y) (mem_univ x)

/-- The unrestricted characteristic requires no smallness condition
on the time integral of the field. -/
def canonical (P : ClassicalDensity T) : RoughSpatialField where
  value := RoughFieldData.extend T (selfField P.f)
  spatial := RoughFieldData.extend T P.J
  bound := P.M
  lip := P.M
  remainder := P.M
  bound_nonneg := (show 0 ≤ P.M from le_max_left ..)
  lip_nonneg := (show 0 ≤ P.M from le_max_left ..)
  remainder_nonneg := (show 0 ≤ P.M from le_max_left ..)
  measurable_value := measurable_extend P.ce
  measurable_spatial := measurable_extend P.cj
  value_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using P.be t ht x
    · simpa [RoughFieldData.extend,ht] using (show 0 ≤ P.M from le_max_left ..)
  value_lipschitz t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using spatial_lip P ht x y
    · simpa [RoughFieldData.extend,ht] using mul_nonneg (show 0 ≤ P.M from le_max_left ..) (norm_nonneg (x-y))
  spatial_bound t x := by
    by_cases ht : t ∈ Icc 0 T
    · simpa [RoughFieldData.extend,ht] using P.bj t ht x
    · simpa [RoughFieldData.extend,ht] using (show 0 ≤ P.M from le_max_left ..)
  spatial_taylor t x y := by
    by_cases ht : t ∈ Icc 0 T
    · simp only [RoughFieldData.extend,ite_eq_left ht,sq,← mul_assoc]
      apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z _ => (P.de t ht z).hasFDerivWithinAt) _
        (convex_closedBall x ‖y-x‖) (Metric.mem_closedBall_self (norm_nonneg _))
        (by rw [Metric.mem_closedBall,dist_eq_norm])
      intro z hz
      have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun u _ => (P.dj t ht u).hasFDerivWithinAt) (fun u _ => P.bh t ht u)
        convex_univ (mem_univ x) (mem_univ z)
      rw [Metric.mem_closedBall,dist_eq_norm] at hz
      exact h.trans (mul_le_mul_of_nonneg_left hz (show 0 ≤ P.M from le_max_left ..))
    · simpa [RoughFieldData.extend,ht] using mul_nonneg (show 0 ≤ P.M from le_max_left ..) (sq_nonneg ‖y-x‖)


lemma mild (P : ClassicalDensity T) : Mild (P.f 0) P.c₀ P.cf T P.f := by
  have eq : shift P 0 = P.f := by funext t; change P.f (0+t) = P.f t; rw [zero_add]
  simpa only [eq] using shifted P (s:=0) (d:=T) le_rfl (by simp) le_rfl le_rfl

def trajectories (P : ClassicalDensity T) (hs : s ∈ Icc 0 T) :
    RoughIntegralFlow 0 T s (vector P.f) where
  atPhase := ((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).atPhase
  continuousOn := ((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).continuousOn
  equation z t ht := by
    rw [((canonical P).flow hs (g:=fun _ => 0) integrableOn_zero).equation z t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    simp [RoughSpatialField.phase,vector,canonical,RoughFieldData.extend,uIcc_subset_Icc hs ht hr]

lemma preserves (P : ClassicalDensity T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (fun z => (trajectories P hs).atPhase z t) volume volume := by
  apply (canonical P).flow_measurePreserving hs ht (g:=fun _ => 0) (integrableOn_zero)
  intro r hr x u v
  simpa [canonical,RoughFieldData.extend,hr] using P.sym r hr x u v

end
end CoulombR3.Section4.InitialWindow
