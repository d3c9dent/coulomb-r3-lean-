import CoulombR12.ImpulseDetails.Total
import CoulombR12.ImpulseDetails.External

/-! The short-piece constants, including the unrestricted zero-Lipschitz case, and the integrated work for the actual driving force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.EnergyFloor
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open ImpulseDetails
variable {k : ℕ} {S : GroupSystem k} {Q U M t g L G : ℝ} {i j : Fin k}
set_option synthInstance.maxSize 8192

def time (k : ℕ) (L : ℝ) := (1 + 160*(k:ℝ)^2*L)⁻¹
def impulse (k : ℕ) (M : ℝ) := (k:ℝ)^2 * (3+k*M)
def level (k : ℕ) (M : ℝ) := max 1 (16*((k:ℝ)^2 * M + impulse k M)+1)
def top (S : GroupSystem k) (Q : ℝ) := max Q (size S)

theorem clock (k : ℕ) (hn : 0 ≤ L) :
    0 < time k L ∧ time k L ≤ 1 ∧ 10*(k:ℝ)^2*L*(time k L)^2 ≤ 1/16 ∧
    (L = 0 → time k L = 1) := by
  have d : 0 < 1 + 160*(k:ℝ)^2*L := by positivity
  have tp : 0 < time k L := inv_pos.mpr d
  have tm : time k L ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  refine ⟨tp,tm,?_,by intro h;simp [time,h]⟩
  have h : 10*(k:ℝ)^2*L*time k L ≤ 1/16 := by
    rw [time,←div_eq_mul_inv,div_le_iff₀ d]
    linarith
  exact (mul_le_mul_of_nonneg_left (show (time k L)^2 ≤ time k L by rw [sq]; exact mul_le_of_le_one_right tp.le tm) (by positivity)).trans h

def Local (S : GroupSystem k) (Q : ℝ) : Prop :=
  S.L₀ = 0 ∨ (S.t₁-S.t₀ ≤ time k S.L₀ ∧
    ∀ i j, ∀ t ∈ S.J, S.r i j t ≤ 10*k*time k S.L₀*top S Q)

theorem paid (S : GroupSystem k) (qp : 0 < Q) (loc : Local S Q)
    (ext : ∀ i, (∫ t in S.t₀..S.t₁, ‖S.B i t‖) ≤ M*Q) :
    work S ≤ 10*k*S.L₀*(time k S.L₀)^2*top S Q+k*M*Q := by
  have add := S.hB_int
  have x : 0 ≤ top S Q := qp.le.trans (le_max_left ..)
  have f : (∫ t in S.t₀..S.t₁, spread S.F t) ≤
      10*k*S.L₀*(time k S.L₀)^2*top S Q := by
    rcases loc with z|⟨l,h⟩
    · rw [free S z,z];simp
    exact (force_integral S).trans (short S l x h)
  have g : ∀ i ∈ Finset.univ, IntervalIntegrable (fun t => ‖S.B i t‖) volume S.t₀ S.t₁ :=
    fun i _ => (add i).norm
  rw [work,intervalIntegral.integral_add (spread_int S.hF_int)
    (intervalIntegrable_finset_sum_real Finset.univ g),
    integral_finset_sum_real Finset.univ g]
  apply add_le_add f
  exact (Finset.sum_le_sum (fun i _ => ext i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc])

end
end CoulombR12.EnergyFloor
