import CoulombR12.Returns.TwoTime
import CoulombR12.Returns.Fibres

/-! Unit weights, including a proof of (W) for the explicit interval (C). -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
open Window
variable {T R d c s t p H : ℝ} {P : Density T} {I : C11.Datum}

def unitWeights : Weights where
  θ := fun _ => 1
  Γ := fun _ => 1
  θ_lip := (LipschitzWith.const _).locallyLipschitz
  Γ_lip := (LipschitzWith.const _).locallyLipschitz
  θ_nn _ := zero_le_one
  order _ := le_rfl
  Γ_le _ := le_rfl

theorem unit_mass (μ : Measure PhasePoint) [IsFiniteMeasure μ] : massCondition unitWeights μ := by
  intro A _
  simp [unitWeights]

theorem unit_elastic (P : Density T) : elasticCondition unitWeights P := by
  intro R _
  refine ⟨1,1,one_pos,le_rfl,?_⟩
  intros
  simp [unitWeights]

theorem unit_weighted (P : Density T) (R d k p : ℝ) :
    weighted unitWeights P R d k p = (tests T R d).real (hit P p) := by
  simp [weighted,pairWeight,unitWeights]

theorem ae_away (T R d : ℝ) :
    ∀ᵐ q ∂away T R d, q.1.1 ∈ Icc 0 T ∧ q.2 ∈ Icc 0 T ∧ d ≤ |q.2-q.1.1| := by
  have a : ∀ᵐ t ∂times T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have b : ∀ᵐ l ∂launches T R, l.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae a
  have f : ∀ᵐ q ∂observations T R, q.1.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae b
  have g : ∀ᵐ q ∂observations T R, q.2 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_snd.ae a
  exact (ae_restrict_of_ae f).and ((ae_restrict_of_ae g).and (ae_restrict_mem (lag_meas d)))

def Separated (P : Density T) (c : ℝ) :=
  ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x v w : R3,
    c * |t-s| * ‖v-w‖ ≤ dist (pos P ((s,x),t) v) (pos P ((s,x),t) w)

theorem velocity_ball (h : Separated P c) (hc : 0 < c) (hd : 0 < d) (_hp : 0 < p)
    (q : Observation) (hs : q.1.1 ∈ Icc 0 T) (ht : q.2 ∈ Icc 0 T)
    (e : d ≤ |q.2-q.1.1|) (v : R3) :
    {w | dist (pos P q v) (pos P q w) ≤ p} ⊆ closedBall v (p/(c*d)) := by
  intro w hw
  rw [mem_closedBall,dist_comm,dist_eq_norm,le_div_iff₀' (mul_pos hc hd)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e hc.le)
    (norm_nonneg _)).trans ((h _ hs _ ht q.1.2 v w).trans hw)

theorem separate_volume (h : Separated P c) (hc : 0 < c) (hd : 0 < d) (hp : 0 < p) (R : ℝ) :
    (tests T R d).real (hit P p) ≤ (away T R d).real univ *
      ((velocities R).real univ * ((p/(c*d))^3 * unitBallVolumeR3)) := by
  apply fibre_bound (hit_closed P p).measurableSet
  filter_upwards [ae_away T R d] with q hq
  have m : MeasurableSet (Prod.mk q ⁻¹' hit P p) :=
    (hit_closed P p).measurableSet.preimage (measurable_const.prodMk measurable_id)
  refine fibre_bound m (Eventually.of_forall fun v => ?_)
  rw [←volume_real_closedBall_R3 v (by positivity : 0 ≤ p/(c*d))]
  refine ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne ?_
  exact le_trans (Measure.restrict_le_self (μ:=volume) (s:=ball (0:R3) R) _)
    (measure_mono (velocity_ball h hc hd hp q hq.1 hq.2.1 hq.2.2 v))

theorem unit_returns (h : Separated P c) (hc : 0 < c) : returnCondition unitWeights P := by
  intro R d η _ hd he
  let C := (away T R d).real univ * (velocities R).real univ * unitBallVolumeR3 / (c*d)^3
  have m := unitBallVolumeR3_nonneg
  have a : 0 ≤ C := by unfold C; positivity
  refine ⟨1,C,le_rfl,a,?_⟩
  intro p hp hu
  rw [unit_weighted]
  refine (separate_volume h hc hd hp R).trans ?_
  have l : p^3 ≤ p^(3-η) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp hu.le (by push_cast; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left l a)
  unfold C
  rw [div_pow]
  exact le_of_eq (by ring)

theorem separated_of_small (P : Density T) (hH : 0 ≤ H)
    (hb : Local.Bound (canonical P) 0 T H) (hs : H*T^2 ≤ 1/4) : Separated P (1/2) := by
  intro a ha b h x v w
  have ht : |b-a| ≤ T := abs_le.mpr ⟨by linarith [h.1,ha.2],by linarith [h.2,ha.1]⟩
  have sm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 2) hH).trans hs
  have leg := PhaseChain.leg (B:=canonical P) (ordered:=true) ha h (g:=fun _ => 0)
    integrableOn_zero
  have e := Local.chain_separates hb leg hH (by norm_num : (0:ℝ) ≤ 1/2)
    (by linarith) x v w
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at e
  simp only [pos,P.move_eq ha h,dist_eq_norm]
  exact e

theorem window_separates (tp : 0 ≤ T) (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    Separated P (1/2) := by
  refine separated_of_small P (slope_pos I).le ?_ ((square tw tp).trans (by norm_num))
  intro u hu x y
  have a := slope_bound hu hi (bootstrap P tp hi tw _ hu)
  have b := Picard.Jet.mean (P.de u hu) (P.bd u hu) x y
  simpa only [canonical,RoughFieldData.extend,ite_eq_left hu] using
    b.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))

theorem unit_window (tp : 0 ≤ T) (hi : P.f 0 = I.p) (tw : T ≤ T₀ I) :
    Hypotheses unitWeights P := by
  have := P.prob
  exact ⟨unit_mass _,unit_elastic _,unit_returns (window_separates tp hi tw) (by norm_num)⟩

end Returns
end
end CoulombR12
