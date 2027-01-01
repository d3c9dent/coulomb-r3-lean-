import CoulombR12.Inflate.Velocity
import CoulombR3.Section2.PinDensity

/-! Uniform integration in the ordinary pin law, including the whole negative interval. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

variable {g : RoughPin → ℝ} {ν : Measure R3} [IsProbabilityMeasure ν]
def Sections (a T K : ℝ) (g : RoughPin → ℝ) :=
  ∀ t ∈ Icc (-a) T, ∀ x : R3, diameter K (fun v => g (t,x,v))

lemma phase (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    (m : Measurable g) (h : Sections a T K g) (ζ : ℝ) (ν : Measure R3) [IsProbabilityMeasure ν]
    (t : ℝ) (v : t ∈ Icc (-a) T) :
    (∫⁻ z, major N ζ C (g (t,z)) ∂ν.prod (roughPinVelocityLaw R)) ≤
      ENNReal.ofReal (estimate N ζ K C) := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  have mg : Measurable fun z => major N ζ C (g (t,z)) :=
    ((major_meas ..).comp m).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ mg.aemeasurable]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (estimate N ζ K C)) ?_).trans_eq
    (by rw [lintegral_const,measure_univ,mul_one])
  intro x
  exact velocity hp kp cp (h t v x)
    (m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) ζ R

lemma single (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    (m : Measurable g) (h : Sections a T K g) (ζ : ℝ)
    (dom : μ ≤ ENNReal.ofReal D • FreePin.ref a T R ν) :
    (∫⁻ p, major N ζ C (g p) ∂μ) ≤
      ENNReal.ofReal D * (ENNReal.ofReal (estimate N ζ K C) * ENNReal.ofReal (T+a)) := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  refine (lintegral_mono' dom (le_refl _)).trans ?_
  have mg : Measurable fun p => major N ζ C (g p) := (major_meas ..).comp m
  rw [lintegral_smul_measure,smul_eq_mul,FreePin.ref,lintegral_prod _ mg.aemeasurable]
  apply mul_le_mul_right
  refine (lintegral_mono_ae (g:=fun _ => ENNReal.ofReal (estimate N ζ K C)) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact phase hp kp cp rp m h ζ ν t ht
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_neg_eq_add]

end
end CoulombR12.Inflate
