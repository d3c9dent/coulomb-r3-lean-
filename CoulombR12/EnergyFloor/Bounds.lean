import CoulombR12.EnergyFloor.Work

/-! Work and virial bounds with the actual U and Φ of an occupation piece. The two terms are left separate before choosing the large-speed regime. -/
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

structure Piece (S : GroupSystem k) (Q M g : ℝ) : Prop where
  kp : 0 < k
  qp : 0 < Q
  mn : 0 ≤ M
  gn : 0 ≤ g
  local_bound : Local S Q
  forcing : ∀ i, (∫ t in S.t₀..S.t₁, ‖S.B i t‖) ≤ M*Q
  perturbation : ∀ i, ∀ t ∈ S.J, ‖S.g i t‖ ≤ g
  small : 2*g ≤ Q/2
  fourth : S.N*g^4*(S.t₁-S.t₀) ≤ Q

variable (h : Piece S Q M g)
include h

theorem impulse_bound : S.A_val ≤ impulse k M * top S Q := by
  have m := h.mn
  have q := h.qp
  have kl : (1:ℝ) ≤ k := by exact_mod_cast h.kp
  have u : Q ≤ top S Q := le_max_left ..
  have up := q.trans_le u
  have l := S.hL₀
  have a : 10*k*S.L₀*(time k S.L₀)^2 ≤ 1 := by
    calc
      _ ≤ 10*(k:ℝ)^2*S.L₀*(time k S.L₀)^2 := by
        have hi : (k:ℝ) ≤ (k:ℝ)^2 := le_self_pow₀ kl (by decide)
        gcongr
      _ ≤ 1 := (clock k l).2.2.1.trans (by norm_num)
  have b := S.virial_A_bound (size_nn S) h.gn
    (fun i j t ht => (below S.u i j t).trans (size_le S ht)) h.perturbation
    (spread_int S.hF_int) (fun i j t _ => below S.F i j t)
  have w := paid S q h.local_bound h.forcing
  change S.A_val ≤ (k:ℝ)^2 * (size S + work S + S.N*g^4*(S.t₁-S.t₀)) at b
  rw [impulse,mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_left (by
    linarith only [h.fourth,w,u,show size S ≤ top S Q from le_max_right ..,
      mul_le_mul_of_nonneg_right a up.le,mul_le_mul_of_nonneg_left u
        (show 0 ≤ (k:ℝ)*M by positivity)]) (sq_nonneg _))

theorem variation {a b : ℝ} (ha : a ∈ S.J) (hb : b ∈ S.J) :
    |S.H_val b - S.H_val a| ≤ 10*(k:ℝ)^2*S.L₀*(time k S.L₀)^2 * (top S Q)^2 +
      ((k:ℝ)^2*M+impulse k M) * top S Q * Q := by
  have u : 0 < top S Q := h.qp.trans_le (le_max_left ..)
  have p := S.H_osc_bound (size_nn S) h.gn
    (fun i j t ht => (below S.u i j t).trans (size_le S ht)) h.perturbation
    (spread_int S.hF_int) (fun i j t _ => below S.F i j t) ha hb
  have w := paid S h.qp h.local_bound h.forcing
  have gq : 2*g ≤ Q := h.small.trans (half_le_self h.qp.le)
  have a₁ := mul_le_mul (mul_le_mul_of_nonneg_left
    (show size S ≤ top S Q from le_max_right ..) (Nat.cast_nonneg k (α:=ℝ))) w
    (work_nn S) (by positivity)
  have a₂ := mul_le_mul gq (impulse_bound h) S.A_val_nonneg h.qp.le
  exact p.trans ((add_le_add a₁ a₂).trans_eq (by ring))

end
end CoulombR12.EnergyFloor
