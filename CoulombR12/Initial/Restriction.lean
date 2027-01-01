import CoulombR12.Convergence.Probability

/-! Using the ATG initial-data library on the same product space.
The restriction here has the identical initial density, support and
constants. It is used solely for estimates on initial phases. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}

def length (B : IntervalBackground) := min B.Tbar (1 / (32*(1+B.L0)))
theorem pos (B : IntervalBackground) : 0 < length B :=
  lt_min B.hTbar (by positivity [B.hL0])
theorem left (B : IntervalBackground) : length B ≤ B.Tbar := min_le_left ..
theorem right (B : IntervalBackground) : length B ≤ B.T := (left B).trans B.hTbar_le
theorem one (B : IntervalBackground) : length B ≤ 1 := (right B).trans B.hT_le_one
theorem sub (B : IntervalBackground) : Icc 0 (length B) ⊆ Icc 0 B.T :=
  Icc_subset_Icc_right (right B)
theorem sub₂ (B : IntervalBackground) : Icc (-length B) (length B) ⊆ Icc (-B.Tbar) B.T :=
  Icc_subset_Icc (neg_le_neg (left B)) (right B)

def base (B : IntervalBackground) : VlasovBackground where
  T := length B
  hT := pos B
  hT_le_one := one B
  L0 := B.L0
  hL0 := B.hL0
  C0 := B.C0
  hC0 := B.hC0
  Emax := B.Emax
  hEmax := B.hEmax
  E := B.E
  f := B.f
  Cf := B.Cf
  hCf := B.hCf
  hE_cont := B.hE_cont.mono (prod_mono (sub B) (Subset.refl _))
  hE_bound t ht := B.hE_bound t (sub B ht)
  hE_lip t ht := B.hE_lip t (sub B ht)
  hE_bound_global := B.hE_bound_global
  hE_lip_global := B.hE_lip_global
  hE_self t ht := B.hE_self t (sub B ht)
  hf_meas := B.hf_meas
  hf_nonneg t ht := B.hf_nonneg t (sub B ht)
  hf_bound t ht := B.hf_bound t (sub B ht)
  hf_lip t ht := B.hf_lip t (sub B ht)
  hf_support t ht := B.hf_support t (sub B ht)
  hf_prob t ht := B.hf_prob t (sub B ht)
  Φ := B.Φ
  hΦ_meas := B.hΦ_meas
  hΦ_joint := B.hΦ_joint
  hΦ_ode_pos t ht := B.hΦ_ode_pos t (sub B ht)
  hΦ_ode_vel t ht := B.hΦ_ode_vel t (sub B ht)
  hΦ_cont_pos z := (B.hΦ_cont_pos z).mono (sub B)
  hΦ_cont_vel z := (B.hΦ_cont_vel z).mono (sub B)
  hΦ_transport t ht := B.hΦ_transport t (sub B ht)

def rate (B : IntervalBackground) (t : ℝ) := if t < 0 then 0 else B.L0

theorem eq (B : IntervalBackground) (ht : 0 ≤ t) : rate B t = B.L0 :=
  ite_eq_right (not_lt.mpr ht)

theorem small (B : IntervalBackground) :
    ∫ t in Icc (0:ℝ) (length B), (t + length B) * rate B t ≤ 1/16 := by
  have k : length B ≤ 1 / (32*(1+B.L0)) := min_le_right ..
  have h := (le_div_iff₀ (by positivity [B.hL0] : 0 < 32*(1+B.L0))).mp k
  have z := pos B
  rw [setIntegral_congr_fun measurableSet_Icc (g:=fun t => (t+length B)*B.L0)
    (fun _ ht => by rw [eq B ht.1])]
  apply le_trans (setIntegral_mono_on
    (show IntegrableOn (fun t => (t+length B)*B.L0) (Icc 0 (length B)) volume from
      (by fun_prop : Continuous (fun t : ℝ => (t+length B)*B.L0)).continuousOn.integrableOn_Icc)
    (integrableOn_const (μ:=volume) (s:=Icc (0:ℝ) (length B)) (C:=(2*B.L0))) measurableSet_Icc
    (fun t ht => mul_le_mul_of_nonneg_right (by linarith [ht.2,one B]) B.hL0))
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left z.le,smul_eq_mul]
  linarith

end
end CoulombR12.Initial
