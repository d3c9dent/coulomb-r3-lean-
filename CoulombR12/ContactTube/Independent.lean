import CoulombR12.ContactTube.Flight

/-! The independent contact estimate at arbitrary times and the impact volume for linear motion. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ContactTube
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open BlockVolume (Index date select)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Γ : ℝ → R3}
    {Y : ℝ → Ω → R3} {a T b C c M L R s t : ℝ} {F : FlowData a T}

open IntervalBackground (unitBallVolumeR3_pos volume_closedBall_R3)

/-- Arbitrary observation intervals and sampling laws. A uniform bound
on the spatial density is sufficient. -/
lemma by_density (tp : 0 ≤ T) (mn : 0 ≤ M) (cp : 0 ≤ C)
    (ac : AbsolutelyContinuousOnInterval Γ 0 T) (bp : 0 < b)
    (speed : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖Y t x-Y s x‖ ≤ M*(t-s))
    (meas : ∀ t ∈ Icc 0 T, Measurable (Y t))
    (density : ∀ t ∈ Icc 0 T, (μ.map (Y t)) ≤ ENNReal.ofReal C • volume) :
    μ {x | ∃ t ∈ Icc 0 T, ‖Y t x-Γ t‖ ≤ b} ≤
      ENNReal.ofReal (8*(C*unitBallVolumeR3)*(b^3+b^2*(M*T+length Γ T))) := by
  let E := {x | (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖Y t x-Y s x‖ ≤ M*(t-s)) ∧
    ∃ t ∈ Icc 0 T, ‖Y t x-Γ t‖ ≤ b}
  refine le_trans (measure_mono_ae (t:=E) ?_) (sweep (Y:=fun t x => Y t x-Γ t)
    tp bp (mul_nonneg cp unitBallVolumeR3_pos.le) (scale ac mn) ?_ (fun _ h => h.2) ?_)
  · filter_upwards [speed] with x h
    exact fun hx => ⟨h,hx⟩
  · intro x h s hs t ht
    exact movement ac (y:=fun r => Y r x) h.1 hs ht
  intro t ht
  have l := density t ht (closedBall (Γ t) (2*b))
  rw [Measure.map_apply (meas _ ht) measurableSet_closedBall,smul_apply,
    smul_eq_mul,volume_closedBall_R3 _ (by positivity),← ENNReal.ofReal_mul cp,← mul_assoc] at l
  simpa only [preimage,mem_ofPred_eq,mem_closedBall,dist_eq_norm] using l

/-- Straight paths include all closest approaches with impact parameter
in [b,2b]. No restriction of the initial position is needed. -/
theorem straight (v : R3) (tp : 0 ≤ T) (bp : 0 < b) :
    volume {x : R3 | ∃ t ∈ Icc 0 T, ‖x+t • v‖ ≤ 2*b} ≤
      ENNReal.ofReal (8*unitBallVolumeR3*((2*b)^3+(2*b)^2*(‖v‖*T))) := by
  apply sweep (Y:=fun t x => x+t • v) (f:=fun t => ‖v‖*t)
    tp (by positivity) unitBallVolumeR3_pos.le _ _ (fun _ h => h)
  · intro t _
    have l : {x : R3 | ‖x+t • v‖ ≤ 2*(2*b)} = closedBall (-(t • v)) (2*(2*b)) := by
      ext x
      simp only [mem_ofPred_eq,mem_closedBall,dist_eq_norm,sub_neg_eq_add]
    rw [l,volume_closedBall_R3 _ (by positivity)]
  · intro t h
    exact ⟨mul_nonneg (norm_nonneg _) h.1,mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩
  intro x _ s _ t _
  rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,←mul_sub,
    abs_mul,abs_of_nonneg (norm_nonneg _),mul_comm]

end
end CoulombR12.ContactTube
