import CoulombR3.Section4.QuadraticFinite
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Quadratic
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
    {f : X → Y → ℝ} {ρ : Measure PhasePoint}


def massConst (B : ExtendedBackground) :=
  B.Cf * volume.real (Metric.ball (0:PhasePoint) 1)

lemma const_nn (B : ExtendedBackground) : 0 ≤ massConst B :=
  mul_nonneg B.hCf.le measureReal_nonneg

lemma ball_cost (ht : t ∈ Icc 0 B.T) (hr : 0 ≤ r) (z : PhasePoint) :
    (phaseDensity (B.f t)).real (Metric.closedBall z r) ≤ massConst B * r^6 := by
  have haar : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let A := Metric.closedBall z r
  have h : MeasurableSet A := measurableSet_closedBall
  have fin : Integrable (A.indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (isCompact_closedBall z r).measure_lt_top.ne).integrable_indicator h
  have q := integral_phaseDensity_le B.toVlasovBackground ht
    (fun x => indicator_nonneg (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) x) fin
  rw [integral_indicator_const _ h,integral_indicator_const _ h,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one] at q
  apply q.trans_eq
  have dim : Module.finrank ℝ PhasePoint = 6 := by
    simp [PhasePoint,R3,Module.finrank_prod]
  unfold A massConst
  rw [Measure.addHaar_real_closedBall _ _ hr,dim]
  ring

def unionBall (x : State n) (r : ℝ) := ⋃ i, Metric.closedBall (x i) r

lemma margin (ht : t ∈ Icc 0 B.T) (x : State n)
    (hr : 0 ≤ r) (l : n * (massConst B * r^6) ≤ (1:ℝ)/2) :
    1/2 ≤ (phaseDensity (B.f t)).real (unionBall x r)ᶜ := by
  have := B.hf_prob _ ht
  rw [probReal_compl_eq_one_sub (show MeasurableSet (unionBall x r) from
    MeasurableSet.iUnion fun _ => measurableSet_closedBall)]
  have b := (measureReal_iUnion_fintype_le (μ:=phaseDensity (B.f t))
    (fun i => Metric.closedBall (x i) r)).trans
      (Finset.sum_le_sum fun i _ => ball_cost ht hr (x i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  unfold unionBall
  linarith

lemma min_cost (x : State n) (ρ : Measure PhasePoint) [IsProbabilityMeasure ρ] [NeZero n]
    (h : confined ρ R) (hr : 0 ≤ r) (m : 1/2 ≤ ρ.real (unionBall x r)ᶜ) :
    r^2/2 ≤ w2 (empirical x) ρ ^ 2 := by
  rw [w2_sq]
  apply le_csInf (w2_has x h)
  rintro _ ⟨π,p,hi,rfl⟩
  have hm : MeasurableSet (unionBall x r)ᶜ :=
    (MeasurableSet.iUnion fun _ => measurableSet_closedBall).compl
  let g := (unionBall x r)ᶜ.indicator (fun _ => r^2)
  have mg : Measurable g := measurable_const.indicator hm
  have := p.prob
  calc
    _ ≤ ρ.real (unionBall x r)ᶜ * r^2 := by nlinarith [mul_le_mul_of_nonneg_right m (sq_nonneg r)]
    _ = ∫ z, g z.2 ∂π := by rw [p.intRight mg]; exact (integral_indicator_const _ hm).symm
    _ ≤ _ := by
      have a : Integrable g ρ := (integrable_const _).indicator hm
      have e : Integrable (fun z => g z.2) π :=
        (integrable_map_measure mg.aestronglyMeasurable measurable_snd.aemeasurable).mp
          (by rwa [p.right])
      apply integral_mono_ae e hi
      filter_upwards [p.lift_left (empirical_ae x)] with z hz
      change g z.2 ≤ sq z.1 z.2
      unfold g
      rw [indicator]
      split_ifs with u
      · obtain ⟨i,eq⟩ := hz
        have l : r ≤ ‖z.1-z.2‖ := le_of_not_ge fun d => u (mem_iUnion.mpr ⟨i,by
          rw [eq,Metric.mem_closedBall,dist_comm,dist_eq_norm];exact d⟩)
        exact (pow_le_pow_left₀ hr l _).trans (sq_lower ..)
      exact sq_nn ..

end
end CoulombR3.Section4.Quadratic
