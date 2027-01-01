import CoulombR12.Launch.Marks

/-! Uniform mark cost with one independent parent fixed. This part has
no launch-test or return-volume hypothesis. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move

variable {Q : ℝ} {w : PhasePoint}

def velocity_set (P : Density T) (z : PhasePoint) (Q : ℝ) :=
  translate (fun t => -(P.move 0 t z).2) ⁻¹' (Icc 0 T ×ˢ closedBall (0:R3) (speed P Q))

lemma velocity_set_volume (tn : 0 ≤ T) (P : Density T) (z : PhasePoint) (qp : 0 < Q) :
    MeasurableSet (velocity_set P z Q) ∧ volume (velocity_set P z Q) ≠ ⊤ ∧
    volume.real (velocity_set P z Q) = T*(speed P Q ^3*unitBallVolumeR3) := by
  have g := translate_volume (f:=fun t => -(P.move 0 t z).2) (P.curve_cont 0 z).snd.neg.measurable
  have m : MeasurableSet (Icc 0 T ×ˢ closedBall (0:R3) (speed P Q)) :=
    measurableSet_Icc.prod measurableSet_closedBall
  refine ⟨m.preimage g.measurable,?_,?_⟩
  · rw [velocity_set,g.measure_preimage m.nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top isCompact_Icc.measure_lt_top.ne measure_closedBall_lt_top.ne
  rw [velocity_set,g.measureReal_preimage m.nullMeasurableSet,Measure.volume_eq_prod,
    measureReal_prod_prod,volume_real_closedBall_R3 _ (speed_pos P qp).le,
    Real.volume_real_Icc,sub_zero,max_eq_left tn]

lemma cap_short (dp : 0 < d) (pp : 0 < p) (qp : 0 < Q) (tn : 0 ≤ T) (small : p ≤ Q) :
    volume (marked P K z d p Q) ≠ ⊤ ∧
      min (d/4) 1 * volume.real (marked P K z d p Q) ≤
        8*unitBallVolumeR3^2*T*p^2*(2*growth P)^4*Q^4 := by
  obtain ⟨m,f,l⟩ := velocity_set_volume tn P z qp
  have a : marked P K z d p Q ⊆ hit P (ordinary P z) d p (speed P Q) (velocity_set P z Q) := by
    apply mark_hit qp
    intro w h t ht _ _ _ _ _
    refine ⟨ht,mem_closedBall_zero_iff.mpr ?_⟩
    change ‖(P.move 0 t w).2 + -(P.move 0 t z).2‖ ≤ _
    rw [←sub_eq_add_neg,←dist_eq_norm]
    exact (le_max_right _ _).trans (control h qp ht)
  obtain ⟨i,j⟩ := duration_le dp pp (speed_pos P qp) (by norm_num : (0:ℝ)<1)
    (by rw [one_mul]; exact small.trans (speed_le tn qp)) m f (fun _ w => w.1) a
  rw [mul_one,l] at j
  exact ⟨i,j.trans_eq (by unfold speed; ring)⟩

theorem slow_ball (tn : 0 ≤ T) (qp : 0 < Q)
    {E : Set PhasePoint} (h : ∀ w ∈ E, ∃ t ∈ Icc 0 T, dist (P.move 0 t w) (P.move 0 t z) ≤ Q) :
    volume E ≠ ⊤ ∧ volume.real E ≤ (2*growth P)^6*unitBallVolumeR3^2*Q^6 := by
  have sp := speed_pos P qp
  have sub : E ⊆ closedBall z.1 (speed P Q) ×ˢ closedBall z.2 (speed P Q) := by
    intro w hw
    obtain ⟨t,ht,j⟩ := h w hw
    have b := Chart.all_times (P:=P) (z:=w) (w:=z) (H:=(0:Force T)) (by simpa using qp.le :
      (0:Force T).cost ≤ Q) ht (by rwa [Force.zero_go]) (left_mem_Icc.mpr tn)
    rw [Force.zero_go,P.move_self (left_mem_Icc.mpr tn),P.move_self (left_mem_Icc.mpr tn),
      Prod.dist_eq] at b
    exact max_le_iff.mp b
  have f := ((isCompact_closedBall z.1 (speed P Q)).prod
    (isCompact_closedBall z.2 (speed P Q))).measure_lt_top (μ:=volume)
  refine ⟨ne_top_of_le_ne_top f.ne (measure_mono sub),(measureReal_mono sub f.ne).trans_eq ?_⟩
  rw [Measure.volume_eq_prod,measureReal_prod_prod,volume_real_closedBall_R3 _ sp.le,
    volume_real_closedBall_R3 _ sp.le]
  unfold speed
  ring

def capConstant (P : Density T) (d : ℝ) :=
  max (8*unitBallVolumeR3^2*T*(2*growth P)^4/min (d/4) 1) ((2*growth P)^6*unitBallVolumeR3^2)

theorem cap (dp : 0 < d) (pp : 0 < p) (qp : 0 < Q) (tn : 0 ≤ T) :
    volume (marked P K z d p Q) ≠ ⊤ ∧
      volume.real (marked P K z d p Q) ≤ capConstant P d*p^2*Q^4 := by
  rcases le_total p Q with h|h
  · obtain ⟨e,b⟩ := cap_short (P:=P) (K:=K) (z:=z) dp pp qp tn h
    refine ⟨e,le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg p)) (by positivity))⟩
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact b.trans_eq (by ring)
  · have m : ∀ w ∈ marked P K z d p Q, ∃ t ∈ Icc 0 T,
        dist (P.move 0 t w) (P.move 0 t z) ≤ Q :=
      fun _ u => by simpa only [Force.zero_go] using u.2.2.1
    obtain ⟨f,b⟩ := slow_ball tn qp m
    have r := growth_pos P
    refine ⟨f,b.trans ?_⟩
    rw [show Q^6 = Q^2*Q^4 by ring,←mul_assoc]
    unfold capConstant
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right ..)
      (pow_le_pow_left₀ qp.le h _) (sq_nonneg _) ((by positivity :
        0 ≤ (2*growth P)^6*unitBallVolumeR3^2).trans (le_max_right ..))) (by positivity)

end LaunchTest
end
end CoulombR12
