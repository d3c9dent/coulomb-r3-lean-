import CoulombR12.Passages.Tail
import CoulombR12.Passages.Short

/-! Local version of the ATG physical profile. The constants in the
time integrals now depend on the number of common cells. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages


structure Profile {k : ℕ} (P : GroupSystem k) (i j : Fin k) where
  Q : ℝ
  c : ℝ
  C : ℝ
  Cq : ℝ
  stop : ℝ
  lag : ℝ
  law : LocalLaw P.N Q (P.r i j) P.t₁ stop lag c
  hQ1 : Q ≤ 1
  hC : 0 < C
  hCq : 1 ≤ Cq
  h0 : P.t₀ = 0
  hsim : P.sim i j
  spread : ∀ a ∈ Icc 0 P.t₁, ∀ t ∈ Icc 0 P.t₁,
    P.r i j t ≤ C * (P.r i j a + Q * |t-a|)
  hq : ∀ t ∈ Icc 0 P.t₁, Q / Cq ≤ P.qScale i j t ∧ P.qScale i j t ≤ Cq * Q
  wide : Lower Q c (P.r i j) P.t₁ (4*lag)

namespace Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} (F : Profile P i j)

def tau (_ : Profile P i j) := first (P.r i j) P.t₁
def ss := second P.N F.Q (P.r i j) P.t₁ F.lag
def K₂ := 2 * cost F.stop F.lag F.c 2
def K₃ := cost F.stop F.lag F.c 3

theorem htau : F.tau ∈ Icc 0 P.t₁ := F.law.first_mem
theorem upper (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    P.r i j t ≤ F.C * (P.r i j (first (P.r i j) P.t₁) + F.Q * |t-first (P.r i j) P.t₁|) :=
  F.spread _ F.htau t ht
theorem hQ : 0 < F.Q := F.law.speed
theorem hc : 0 < F.c := F.law.cp
include F in
theorem hsep : ∀ t ∈ Icc 0 P.t₁, 0 < P.r i j t := F.law.pos
theorem pos₂ : 0 < F.K₂ := mul_pos (by norm_num) (cost_pos _ _ F.hc 2)
theorem pos₃ : 0 < F.K₃ := cost_pos _ _ F.hc 3
theorem hss : 0 ≤ F.ss := F.law.nonneg _
noncomputable def p : ℝ := P.r i j F.tau
noncomputable def h : ℝ := F.p / F.Q
noncomputable def Dscale : ℝ := (P.N * F.p ^ 2 * F.Q)⁻¹
noncomputable def Wscale : ℝ := pulseAmp P.N F.p F.Q
noncomputable def logFactor : ℝ := (1 + |Real.log F.Q|) ^ 2
noncomputable def qFactor : ℝ := F.Cq * (1 + Real.log F.Cq) ^ 2

theorem p_pos : 0 < F.p := F.hsep F.tau F.htau
theorem h_pos : 0 < F.h := div_pos F.p_pos F.hQ
theorem Dscale_pos : 0 < F.Dscale := by
  unfold Dscale; exact inv_pos.mpr (mul_pos (mul_pos P.hN (pow_pos F.p_pos _)) F.hQ)
theorem Wscale_pos : 0 < F.Wscale := by
  unfold Wscale pulseAmp; positivity [P.hN, F.p_pos, F.hQ]

theorem Dscale_eq : F.Dscale = F.Q * F.Wscale := by
  have hN := P.hN.ne'
  have hp := F.p_pos.ne'
  have hQ := F.hQ.ne'
  unfold Dscale Wscale pulseAmp
  field_simp

include F in
theorem r_cont : ContinuousOn (P.r i j) (Icc 0 P.t₁) := by
  exact (((P.hx_cont i).sub (P.hx_cont j)).norm).mono (by rw [F.h0])

include F in
theorem cubic_cont : ContinuousOn (fun t => (P.N * P.r i j t ^ 3)⁻¹) (Icc 0 P.t₁) :=
  (continuousOn_const.mul (F.r_cont.pow 3)).inv₀
    fun t ht => (mul_pos P.hN (pow_pos (F.hsep t ht) _)).ne'

include F in
theorem cubic_integrable : IntegrableOn (fun t => (P.N * P.r i j t ^ 3)⁻¹) (Icc 0 P.t₁) :=
  F.cubic_cont.integrableOn_compact isCompact_Icc

include F in
theorem cubic_nonneg (t : ℝ) (ht : t ∈ Icc 0 P.t₁) : 0 ≤ (P.N * P.r i j t ^ 3)⁻¹ := by
  have := P.hN
  have := F.hsep t ht
  positivity

theorem D_int_eq (_F : Profile P i j) :
    P.D_int i j (Icc 0 P.t₁) = ∫ t in Icc (0 : ℝ) P.t₁, (P.N * P.r i j t ^ 3)⁻¹ := by
  simp only [GroupSystem.D_int, mul_inv, integral_const_mul]

theorem minimum (t) (ht : t ∈ Icc 0 P.t₁) : F.p ≤ P.r i j t := F.law.minimum ht
theorem near (t) (ht : t ∈ Icc 0 P.t₁) (l : |t-F.tau| ≤ F.lag) :
    F.c * (F.p + F.Q * |t-F.tau|) ≤ P.r i j t :=
  F.law.low _ F.htau _ ht l (F.minimum t ht)
theorem peak_eq : F.Dscale = peak P.N F.Q (P.r i j) P.t₁ := rfl
theorem secondary : F.ss ≤ F.Dscale := F.law.bounded _
theorem second_peak (e : 0 < F.ss) :
    ∃ t ∈ Icc 0 P.t₁, ∃ u ∈ Icc 0 P.t₁, F.lag ≤ |t-u| ∧
      min (height P.N F.Q (P.r i j) t) (height P.N F.Q (P.r i j) u) = F.ss :=
  F.law.attained e

theorem cubic_tail {M : ℝ} (hM : 0 ≤ M) :
    (∫ t in (Icc (0 : ℝ) P.t₁ ∩ {t | M * F.h ≤ |t - F.tau|}), (P.N * P.r i j t ^ 3)⁻¹) ≤
      (F.c ^ 3)⁻¹ * F.Dscale * ((1 + M) ^ 2)⁻¹ + F.K₃ * F.ss := F.law.cubic_tail hM

theorem D_int_upper : P.D_int i j (Icc 0 P.t₁) ≤ F.K₃ * F.Dscale := by
  rw [F.D_int_eq]
  exact F.law.total.1

theorem impulse_moment :
    P.I_int i j (Icc 0 P.t₁) ≤ F.K₂ * pulseTheta P.N F.p F.Q * F.Q ∧
      (∫ t in Icc (0 : ℝ) P.t₁, |t - F.tau| / (P.N * P.r i j t ^ 3)) ≤
        (F.c ^ 3)⁻¹ * pulseTheta P.N F.p F.Q + F.stop * F.K₃ * F.ss := by
  refine ⟨?_,F.law.moment⟩
  have l : (∫ t in Icc (0:ℝ) P.t₁, (P.N * P.r i j t ^ 2)⁻¹) ≤
      F.K₂ * pulseTheta P.N F.p F.Q * F.Q := F.law.total.2
  simpa only [GroupSystem.I_int,mul_inv,integral_const_mul] using l

theorem impulse_upper :
    P.I_int i j (Icc 0 P.t₁) ≤ F.K₂ * (F.p * F.Q) * F.Wscale := by
  refine F.impulse_moment.1.trans_eq ?_
  unfold pulseTheta Wscale pulseAmp
  have := P.hN.ne'
  have := F.p_pos.ne'
  have := F.hQ.ne'
  field_simp

end Profile
end Passages
end
end CoulombR12
