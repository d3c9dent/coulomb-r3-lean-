import CoulombR3.Section4.WarmCenter
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


def localCost (I : Initial) (x w : R3) := ∫ v : R3, I.p (x,v)*‖v-w‖^2

lemma cost_cont (I : Initial) (x w : R3) :
    Continuous (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (slice_cont I x).mul (by fun_prop)

lemma cost_compact (I : Initial) (x w : R3) :
    HasCompactSupport (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (slice_compact I x).mul_right (f':=fun v => ‖v-w‖^2)

lemma cost_int (I : Initial) (x w : R3) :
    Integrable (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (cost_cont I x w).integrable_of_hasCompactSupport (cost_compact I x w)

lemma cost_point (w m v : R3) (p : ℝ) :
    p * ‖v-w‖^2 = p * ‖v-m‖^2 + 2 * ⟪m-w, p • (v-m)⟫ + p * ‖m-w‖^2 := by
  have a := norm_add_sq_real (m-w) (v-m)
  rw [show m-w+(v-m)=v-w by abel] at a
  rw [a,real_inner_smul_right]
  ring

lemma variance (I : Initial) (x w : R3) :
    localCost I x w = localCost I x (center I x) + rho I.p x * ‖center I x - w‖^2 := by
  let m := center I x
  have j := center_sub_int I x
  have k := (j.const_inner (m-w)).const_mul (2:ℝ)
  have a := cost_int I x m
  rw [localCost]
  rw [show (fun v : R3 => I.p (x,v)*‖v-w‖^2) = _ from funext (fun v => cost_point w m v (I.p (x,v)))]
  have ak := a.add k
  simp only [Pi.add_def] at ak
  rw [integral_add ak ((slice_int I x).mul_const _),integral_add a k,integral_const_mul,
    integral_inner j,centered,inner_zero_right,mul_zero,add_zero,integral_mul_const]
  rfl

lemma positive_off (I : Initial) (x w : R3) (p : 0 < rho I.p x) :
    ∃ v : R3, 0 < I.p (x,v) ∧ v ≠ w := by
  obtain ⟨v,r,c,rp,cp,u⟩ := open_ball I p
  have f (z : R3) (hz : z ∈ Metric.ball v r) : 0 < I.p (x,z) := by
    rw [factorization I x z]
    exact mul_pos p (cp.trans (u _ hz))
  by_cases e : v = w
  · subst w
    have d : dist (v + (r/2) • axis 0) v = r/2 := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,axis_norm,mul_one,
        Real.norm_of_nonneg (half_pos rp).le]
    exact ⟨_,f _ (mem_ball.mpr (d.trans_lt (half_lt_self rp))),
      dist_pos.mp ((half_pos rp).trans_eq d.symm)⟩
  · exact ⟨v,f v (mem_ball_self rp),e⟩

lemma strict_local (I : Initial) (x w : R3) (p : 0 < rho I.p x) : 0 < localCost I x w := by
  obtain ⟨v,a,b⟩ := positive_off I x w p
  apply (cost_cont I x w).integral_pos_of_hasCompactSupport_nonneg_ne_zero (cost_compact I x w)
    (fun z => mul_nonneg (I.nn (x,z)) (sq_nonneg _)) (x:=v)
  exact (mul_pos a (pow_pos (norm_sub_pos_iff.mpr b) _)).ne'

end
end CoulombR3.Section4.Warm
