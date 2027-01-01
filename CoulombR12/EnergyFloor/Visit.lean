import CoulombR12.EnergyFloor.Large

/-! Both visit alternatives have the same lower bound U²/(16 H₀²). The fast regime uses the whole compact piece. -/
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

theorem either {p : ℝ} (h : Piece S Q M g) (visit : t ∈ S.visitSet p Q i j) :
    Q/2 ≤ ‖S.u i t-S.u j t‖ ∨ Q^2 ≤ (S.N*S.r i j t)⁻¹ ∧ S.sim i j := by
  rcases visit.2.2 with fast|⟨sim,close⟩
  · left
    rw [S.hv_eq i t visit.1,S.hv_eq j t visit.1,add_sub_add_comm] at fast
    have l := fast.trans (norm_add_le (S.u i t - S.u j t) (S.g i t-S.g j t))
    linarith only [l,norm_sub_le (S.g i t) (S.g j t),
      h.perturbation i t visit.1,h.perturbation j t visit.1,h.small]
  refine Or.inr ⟨?_,sim⟩
  have pos : 0 < S.r i j t := S.hsep i j sim.1 sim.2 t visit.1
  rw [le_inv_comm₀ (pow_pos h.qp 2) (mul_pos S.hN pos),inv_eq_one_div,
    le_div_iff₀ (pow_pos h.qp 2)]
  change S.N*Q^2*S.r i j t ≤ 1 at close
  linarith only [close]

theorem visit {p : ℝ} (h : Piece S Q M g) (v : t ∈ S.visitSet p Q i j) :
    (top S Q)^2 / (16 * (level k M)^2) ≤ S.H_val t := by
  have kl : 1 ≤ level k M := le_max_left ..
  have kp := zero_lt_one.trans_le kl
  have up : 0 < top S Q := h.qp.trans_le (le_max_left ..)
  rcases lt_or_ge (level k M * Q) (top S Q) with hi|lo
  · obtain ⟨a,_,_,_,eq,_,_,all⟩ := extrema S
    have floor := (large h hi).2.2
    rw [eq] at floor
    apply le_trans _ (floor.trans (all t v.1).1)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
      (by nlinarith only [one_le_pow₀ kl (n:=2)])
  have low : (top S Q)^2 / (16 * (level k M)^2) ≤ Q^2/16 := by
    rw [div_le_iff₀ (by positivity)]
    exact (pow_le_pow_left₀ up.le lo 2).trans_eq (by ring)
  apply low.trans
  rcases either h v with fast|⟨pair,sim⟩
  · linarith only [pow_le_pow_left₀ (half_pos h.qp).le fast 2,S.norm_u_sub_sq_le_four_H i j t]
  linarith only [pair,potential S i j sim t,sq_nonneg Q]

end
end CoulombR12.EnergyFloor
