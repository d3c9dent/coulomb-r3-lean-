import CoulombR12.Units.Classical
import CoulombR12.Monitor.Local

/-! A time parameter for the ATG measurement lemmas. Only T and Tbar
enter their conclusions. We produce these exact numbers using a
rescaled restriction of the density. All reference curves and fields
in the R12 tests below still use the original solution. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}


open CoulombR3.Section2.Background
open CoulombR3.Section4.Units (Clock)

def asShort (B : IntervalBackground)
    (h : ∫ t in Icc 0 B.T, (t+B.Tbar)*B.D0 t ≤ 1/16) : ExtendedBackground where
  toVlasovBackground := B.toVlasovBackground
  Tbar := B.Tbar
  hTbar := B.hTbar
  hTbar_le := B.hTbar_le
  D0 := B.D0
  hD0_nn := B.hD0_nn
  hD0_zero := B.hD0_zero
  hD0_int := B.hD0_int
  hE_lip_D0 := B.hE_lip_D0
  hfield := h
  Ψ := B.Ψ
  hΨ_meas := B.hΨ_meas
  hΨ0_joint_meas := B.hΨ0_joint_meas
  hΨ_self := B.hΨ_self
  hΨ_zero t ht := B.hΨ_zero t ht
  hΨ_comp t ht u hu := B.hΨ_comp t ht u hu
  hΨ_cont_pos t ht z := B.hΨ_cont_pos t ht z
  hΨ_cont_vel t ht z := B.hΨ_cont_vel t ht z
  hΨ_ode_pos t ht u hu := B.hΨ_ode_pos t ht u hu
  hΨ_ode_vel t ht u hu := B.hΨ_ode_vel t ht u hu
  fExt := B.fExt
  hfExt_meas := B.hfExt_meas
  hfExt_nn t ht := B.hfExt_nn t ht
  hfExt_bound t ht := B.hfExt_bound t ht
  hfExt_support t ht := B.hfExt_support t ht
  hΨ_transport t ht := B.hΨ_transport t ht

def ratioTime (F : FlowData a T) := 1/(32*(1+F.C))

namespace ratioTime
variable (F : FlowData a T)
theorem pos : 0 < ratioTime F := by unfold ratioTime; positivity [F.pos]
theorem le : ratioTime F ≤ 1 := by
  rw [ratioTime,div_le_iff₀ (by positivity [F.pos])]
  linarith [F.pos]

theorem short : (ratioTime F)^3*T ≤ T := by
  exact mul_le_of_le_one_left F.origin.2 (pow_le_one₀ (pos F).le (le F))

theorem scale : Clock (ratioTime F) ((ratioTime F)^3*T) T :=
  ⟨pos F,mul_pos (pow_pos (pos F) _) (F.ha.trans_le F.haT),rfl⟩

def slowed : FlowData a T :=
  ⟨Units.rescale (F.toDensity.shorten (short F)) (scale F),F.ha,F.haT,F.hT⟩

theorem bound (ht : t ∈ Icc 0 T) : (slowed F).extended.D0 t ≤ 1/32 := by
  change (Icc 0 T).indicator (Picard.Tower.gradient (CoulombR3.Section4.Units.scaled (ratioTime F) F.f)) t ≤ _
  have hv := (scale F).mem ht
  have hx : (ratioTime F)^3*t ∈ Icc 0 T := ⟨hv.1,hv.2.trans (short F)⟩
  rw [indicator_of_mem ht,Units.gradient_sup F.toDensity (pos F) hx,F.d_eq _ hx]
  have h : (⨆ x, ‖F.J ((ratioTime F)^3*t) x‖) ≤ F.C := ciSup_le (F.bj _ hx)
  refine (mul_le_mul_of_nonneg_left h (pow_pos (pos F) 6).le).trans ?_
  have hp : (ratioTime F)^6 ≤ ratioTime F := pow_le_of_le_one (pos F).le (le F) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hp F.pos).trans
  rw [ratioTime,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity [F.pos]) (by norm_num)]
  linarith

theorem small : ∫ t in Icc (0:ℝ) T, (t+a)*(slowed F).extended.D0 t ≤ 1/16 := by
  have m : IntegrableOn (fun t => (t+a)*(slowed F).extended.D0 t) (Icc 0 T) volume :=
    (slowed F).extended.hD0_int.continuousOn_mul (by fun_prop) isCompact_Icc
  apply le_trans (setIntegral_mono_on m
    (integrableOn_const (μ:=volume) (s:=Icc (0:ℝ) T) (C:=(1/16:ℝ))) measurableSet_Icc ?_)
  · rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left F.origin.2,smul_eq_mul]
    linarith [F.hT]
  intro t ht
  refine le_trans (mul_le_mul (show t+a ≤ 2 by linarith [ht.2,F.haT,F.hT]) (bound F ht)
    ((slowed F).extended.hD0_nn _) (by norm_num)) ?_
  norm_num

end ratioTime

def clock (F : FlowData a T) : ExtendedBackground :=
  asShort (ratioTime.slowed F).extended (ratioTime.small F)

lemma clock_T (F : FlowData a T) : (clock F).T = T := rfl
lemma clock_bar (F : FlowData a T) : (clock F).Tbar = a := rfl

end
end CoulombR12.Monitor
