import CoulombR12.SingularMoment.Slices

/-! Conditional velocity mean and strictly positive variance. ATG WarmCenter and WarmVariance with C¹,¹ data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularMoment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Section2.Particles
open CoulombR3.Section4.InitialWindow (rho)
open CoulombR3.Section4.Averages
open CoulombR12.Window (speed speed_nn speed_bound occupied rho_c1)
open CoulombR12.C11 (Datum)
open scoped RealInnerProductSpace InnerProductSpace Interval ContDiff
variable {n k : ℕ} {r R b p s t u M : ℝ} {i j : Fin n}
    {x₀ y₀ v₀ w₀ : R3} {I : Datum} {z : PhasePoint}

open CoulombR3.Section4.Warm (axis axis_norm)

def center (I : Datum) (x : R3) : R3 :=
  ∫ v, conditional I x v • v

lemma center_eq (I : Datum) (x : R3) :
    center I x = ∫ v, v ∂fiber I x := by
  rw [fiber,integral_withDensity_eq_integral_toReal_smul
    (conditional_cont I x).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (conditional_nn I x _)]
  rfl

lemma center_meas (I : Datum) : Measurable (center I) := by
  have m : Measurable (uncurry (conditional I)) :=
    I.c1.continuous.measurable.div ((density_cont I).measurable.comp measurable_fst)
  have g : StronglyMeasurable (uncurry (fun x v => conditional I x v • v)) :=
    (m.smul measurable_snd).stronglyMeasurable
  exact g.integral_prod_right.measurable

lemma weighted_int (I : Datum) (x : R3) : Integrable (fun v : R3 => I.p (x,v) • v) :=
  ((slice_cont I x).smul continuous_id).integrable_of_hasCompactSupport
    ((slice_compact I x).smul_right (f':=id))

lemma center_weighted (I : Datum) (x : R3) :
    rho I.p x • center I x = ∫ v : R3, I.p (x,v) • v := by
  rw [center,← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by dsimp only; rw [smul_smul,← factorization]

lemma center_sub_int (I : Datum) (x : R3) :
    Integrable (fun v : R3 => I.p (x,v) • (v - center I x)) := by
  simp_rw [smul_sub]
  exact (weighted_int I x).sub ((slice_int I x).smul_const _)

lemma centered (I : Datum) (x : R3) :
    (∫ v : R3, I.p (x,v) • (v - center I x)) = 0 := by
  simp_rw [smul_sub]
  rw [integral_sub (weighted_int I x) ((slice_int I x).smul_const _),integral_smul_const,
    ← center_weighted]
  exact sub_self _

lemma center_bound (I : Datum) (x : R3) : ‖center I x‖ ≤ speed I := by
  by_cases h : 0 < rho I.p x
  · apply le_of_mul_le_mul_left _ h
    rw [← Real.norm_of_nonneg h.le,← norm_smul,center_weighted,Real.norm_of_nonneg h.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [rho,← integral_mul_const]
    apply integral_mono (weighted_int I x).norm ((slice_int I x).mul_const (speed I))
    intro v
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (I.nn _)]
    by_cases hz : I.p (x,v) = 0
    · rw [hz,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (show ‖v‖ ≤ speed I from speed_bound (I:=I) (z:=(x,v)) hz) (I.nn (x,v))
  · have q := le_antisymm (not_lt.mp h) (density_nn I x)
    simpa [center,conditional,q] using speed_nn I

def localCost (I : Datum) (x w : R3) := ∫ v : R3, I.p (x,v)*‖v-w‖^2

lemma cost_cont (I : Datum) (x w : R3) :
    Continuous (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (slice_cont I x).mul (by fun_prop)

lemma cost_compact (I : Datum) (x w : R3) :
    HasCompactSupport (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (slice_compact I x).mul_right (f':=fun v => ‖v-w‖^2)

lemma cost_int (I : Datum) (x w : R3) :
    Integrable (fun v : R3 => I.p (x,v)*‖v-w‖^2) :=
  (cost_cont I x w).integrable_of_hasCompactSupport (cost_compact I x w)

lemma cost_point (w m v : R3) (p : ℝ) :
    p * ‖v-w‖^2 = p * ‖v-m‖^2 + 2 * ⟪m-w, p • (v-m)⟫ + p * ‖m-w‖^2 := by
  have a := norm_add_sq_real (m-w) (v-m)
  rw [show m-w+(v-m)=v-w by abel] at a
  rw [a,real_inner_smul_right]
  ring

lemma variance (I : Datum) (x w : R3) :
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

lemma positive_off (I : Datum) (x w : R3) (p : 0 < rho I.p x) :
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

lemma strict_local (I : Datum) (x w : R3) (p : 0 < rho I.p x) : 0 < localCost I x w := by
  obtain ⟨v,a,b⟩ := positive_off I x w p
  apply (cost_cont I x w).integral_pos_of_hasCompactSupport_nonneg_ne_zero (cost_compact I x w)
    (fun z => mul_nonneg (I.nn (x,z)) (sq_nonneg _)) (x:=v)
  exact (mul_pos a (pow_pos (norm_sub_pos_iff.mpr b) _)).ne'

end
end CoulombR12.SingularMoment
