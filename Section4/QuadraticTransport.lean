import CoulombR3.Section4.AveragesVariance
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


def factor (B : ExtendedBackground) := Real.exp (max 1 B.L0 * (B.T-0))

lemma factor_pos (B : ExtendedBackground) : 0 < factor B := Real.exp_pos _

lemma flow_lip (S : Background.Solution a T) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖S.extended.Φ t z - S.extended.Φ t w‖ ≤ factor S.extended * ‖z-w‖ := by
  have g := S.field.flow_uniform_lip S.origin ht
    (integrableOn_zero (μ:=volume) (s:=Icc (0:ℝ) T))
  change ‖S.Φ t z - S.Φ t w‖ ≤ _
  rw [S.eval ht,S.eval ht]
  have b := g.dist_le_mul z w
  rw [dist_eq_norm,dist_eq_norm] at b
  exact b

lemma flow_ae (ht : t ∈ Icc 0 B.T) :
    ∀ᵐ z ∂phaseDensity (B.f 0), ‖B.Φ t z‖ ≤ B.C0 :=
  ae_of_ae_map (B.hΦ_meas t).aemeasurable (by rw [B.hΦ_transport _ ht]; exact supports ht)

lemma flow_cost {g : PhasePoint → PhasePoint} (v : ∀ z w, ‖g z-g w‖ ≤ K*‖z-w‖)
    (x y z : PhasePoint) :
    sq x (g z) ≤ 2 * sq x (g y) + 4*K^2 * sq y z := by
  have q := (sq_upper (g y) (g z)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (v y z) 2) (by norm_num))
  rw [mul_pow] at q
  linarith [sq_add x (g y) (g z),mul_le_mul_of_nonneg_left (sq_lower y z) (sq_nonneg K)]

lemma lift_assign [NeZero n] (ht : t ∈ Icc 0 B.T) (kp : 0 < K)
    (v : ∀ z w, ‖B.Φ t z-B.Φ t w‖ ≤ K * ‖z-w‖) (x y : State n) :
    w2 (empirical x) (phaseDensity (B.f t))^2 ≤
      (∑ i, 2 * sq (x i) (B.Φ t (y i))) / n + 4*K^2*assign y (phaseDensity (B.f 0)) := by
  have m : IsProbabilityMeasure (phaseDensity (B.f 0)) := B.hf_prob _ ⟨le_rfl,B.hT.le⟩
  let d (i : Fin n) := 2 * sq (x i) (B.Φ t (y i))
  rw [add_comm,← sub_le_iff_le_add,mul_comm (4*K^2),←div_le_iff₀ (by positivity)]
  apply le_csInf (assign_has y (supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩))
  rintro _ ⟨π,h,_,rfl⟩
  have e := plan_finite h (measurable_of_finite x) (B.hΦ_meas t)
    (Eventually.of_forall (norm_le_pi_norm x)) (flow_ae ht)
  have a := move_cost h (measurable_of_finite x) (B.hΦ_meas t) sq_meas sq_nn e
  rw [B.hΦ_transport t ht] at a
  have il : Integrable (fun p => d p.1) π := by
    have m : MeasurePreserving Prod.fst π (uniform n) := ⟨measurable_fst,h.left⟩
    exact (m.integrable_comp (measurable_of_finite d).aestronglyMeasurable).mpr Integrable.of_finite
  have ir := (assign_finite y h (supports (B:=B) (t:=0) ⟨le_rfl,B.hT.le⟩)).const_mul (4*K^2)
  have b := integral_mono e (il.add ir) (fun p => flow_cost v (x p.1) (y p.1) p.2)
  simp only [Pi.add_apply] at b
  rw [integral_add il ir,h.intLeft (measurable_of_finite d),uniform_integral,integral_const_mul] at b
  rw [div_le_iff₀ (by positivity), sub_le_iff_le_add',mul_comm _ (4*K^2),w2_sq]
  exact a.trans b

end
end CoulombR3.Section4.Quadratic
