import CoulombR12.ArmsDetails.Section

/-! One prescribed vertex or two distinct trajectories at the contracted vertex. The rate γ equals one for unrestricted integration and is the slower speed for the sharpened estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ArmsDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles TreeVolume TwoChords Lag
open ShortTwo (Short Preserves)
open scoped Interval RealInnerProductSpace
variable {B : ExtendedBackground} {L : RoughSpatialField}
    {s t a b c p q r d g h w C R K T N M Q u v : ℝ} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint} {p' q' t' : ℝ} {L₀ : ℝ≥0∞}
    {m σ τ ξ δ β γ μ : ℝ} {E : Set PhasePoint} {A : FlowData a T}
variable (vol : Preserves B L) (localJ : Short L J)

variable (mj : MeasurableSet J) (sub : J ⊆ Kick.span B)
    (cp : 0 < C) (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (mx : Measurable X) (my : Measurable Y) (mz : Measurable Z)
variable {f : Tests} (obs : Pair B L J C p q p' q' σ Z f)
    (rg : Ranges p q p' q') (rad : Radius b R p q p' q' r σ δ γ)

lemma unit :
    ENNReal.ofReal (factor C / b) * volume J = step C J * ENNReal.ofReal (1/b) := by
  rw [step,mul_right_comm,←ENNReal.ofReal_mul (factor_nonneg C),mul_one_div]

lemma weight (cp : 0 < C) : price C γ = price C 1 * ENNReal.ofReal γ := by
  rw [price,price,mul_one,ENNReal.ofReal_mul (kn (by positivity))]

include vol localJ mj sub cp bp mx obs rg rad in
theorem closed (back : X = Z) (e : Edge) (l : List Edge) :
    chain B L J C (last J f) (e::l) X ≤
      step C J ^ (l.length+1) * price C 1 * ENNReal.ofReal γ * ENNReal.ofReal (1/b) := by
  have z : Measurable Z := back ▸ mx
  refine (long vol localJ mj sub cp bp mx z obs rg rad e l).trans_eq ?_
  rw [unit,pow_succ,weight cp]
  ac_rfl

include vol localJ mj sub cp bp mx mz obs rg rad in
theorem through (qp : 0 < Q) (qu : Q ≤ 2)
    (ends : peak J b δ X Z ≤ ENNReal.ofReal (K/(b*Q))) (l : List Edge) :
    chain B L J C (last J f) l X ≤
      (step C J ^ l.length * price C 1 * ENNReal.ofReal (max 2 K)) *
        ENNReal.ofReal γ * ENNReal.ofReal (1/(b*Q)) := by
  have g : 0 ≤ max 2 K := le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left ..)
  have s : ENNReal.ofReal (K/(b*Q)) ≤
      ENNReal.ofReal (max 2 K) * ENNReal.ofReal (1/(b*Q)) := by
    rw [←ENNReal.ofReal_mul g,mul_one_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
  cases l with
  | nil =>
    rw [chain,List.length_nil,pow_zero,one_mul]
    refine (pair vol localJ mj sub cp bp mx obs rg rad).trans ?_
    rw [weight cp]
    exact (mul_le_mul' le_rfl (ends.trans s)).trans_eq (by ac_rfl)
  | cons e l =>
    have y : ENNReal.ofReal (1/b) ≤
        ENNReal.ofReal (max 2 K) * ENNReal.ofReal (1/(b*Q)) := by
      rw [←ENNReal.ofReal_mul g,mul_one_div]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ bp (by positivity),one_mul,mul_comm b]
      exact mul_le_mul_of_nonneg_right (qu.trans (le_max_left ..)) bp.le
    refine (long vol localJ mj sub cp bp mx mz obs rg rad e l).trans ?_
    rw [List.length_cons,unit,pow_succ,weight cp]
    exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl y)).trans_eq (by ac_rfl)

end
end CoulombR12.ArmsDetails
