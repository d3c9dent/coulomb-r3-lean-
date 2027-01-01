import CoulombR12.Kernels.Double

/-! A single W test and a nonnegative Borel function, allowing infinite L¹ norm. Only the actual values of X and V at t enter. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KernelDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbabilityTheory
variable {p q p' q' t t' C M R D d a b s c v r l lam A : ℝ}
  {X V Z U : ℝ → R3} {J : Set ℝ}
set_option synthInstance.maxSize 8192

def H (B : IntervalBackground) (C p q : ℝ) (X V : ℝ → R3) (t : ℝ) (z : PhasePoint) :=
  WIntegrand C p q X V (fun s => (B.Ψ 0 s z).1) (fun s => (B.Ψ 0 s z).2) t

def mass (B : IntervalBackground) (C : ℝ) := B.Cf * unitBallVolumeR3^2 * C^6

def density (B : IntervalBackground) (C : ℝ) :=
  B.Cf * (15/14 : ℝ)^3 * unitBallVolumeR3 * C^3

variable (B : IntervalBackground)

lemma meas (C p q : ℝ) (X V : ℝ → R3) (t : ℝ) : Measurable (H B C p q X V t) := by
  have x := measurable_fst.comp (B.hΨ_meas 0 t)
  have u := measurable_snd.comp (B.hΨ_meas 0 t)
  exact measurable_const.ite
    ((measurableSet_le ((measurable_const (a:=X t)).sub x).norm measurable_const).inter
      (measurableSet_le ((measurable_const (a:=V t)).sub u).norm measurable_const))
    measurable_const

lemma bounded (ht : t ∈ Icc (-B.Tbar) B.T) (cp : 0 < C) (pp : 0 < p) (qp : 0 < q)
    (X V : ℝ → R3) {f : PhasePoint → ℝ≥0∞} {Y : ℝ≥0∞} (hf : ∀ z, f z ≤ Y) :
    ∫⁻ z, H B C p q X V t z * f z ∂(phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (mass B C * q^2) * Y := by
  exact (lintegral_mono fun z => mul_le_mul (le_refl (H B C p q X V t z)) (hf z) zero_le zero_le).trans
    ((lintegral_mul_const _ (meas B C p q X V t)).trans_le
      (mul_le_mul (B.WIntegrand_mass_le ht cp pp qp X V) (le_refl Y) zero_le zero_le))

theorem single (ht : t ∈ Icc (-B.Tbar) B.T) (hu : t' ∈ Icc (-B.Tbar) B.T)
    (ne : t ≠ t') (short : |t'-t| ≤ Local.localTime B.L0)
    (cp : 0 < C) (pp : 0 < p) (qp : 0 < q) (X V : ℝ → R3)
    (F : R3 → ℝ≥0∞) (m : Measurable F) {Y : ℝ≥0∞} (h : ∀ x, F x ≤ Y) :
    ∫⁻ z, H B C p q X V t z * F (B.Ψ 0 t' z).1 ∂(phaseDensity (B.f 0)) ≤
      min (ENNReal.ofReal (mass B C * q^2) * Y)
        (ENNReal.ofReal (density B C/(q*|t-t'|^3)) * ∫⁻ y, F y) :=
  le_min (bounded B ht cp pp qp X V (fun z => h (B.Ψ 0 t' z).1))
    (B.WIntegrand_two_time_le ht hu ne short cp pp qp X V m)

end
end CoulombR12.KernelDetails
