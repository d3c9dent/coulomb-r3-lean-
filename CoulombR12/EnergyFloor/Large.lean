import CoulombR12.EnergyFloor.Extrema
import CoulombR12.EnergyFloor.Bounds

/-! The exact large-speed energy floor, equation relenergy, and the potential of a single pair. -/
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

theorem large (h : Piece S Q M g) (fast : level k M * Q < top S Q) :
    sInf (S.H_val '' S.J) = sSup (S.H_val '' S.J) - oscillation S ∧
    (top S Q)^2/4 - (1/16+1/16)*(top S Q)^2 = (top S Q)^2/8 ∧
    (top S Q)^2/8 ≤ sInf (S.H_val '' S.J) := by
  refine ⟨identity S,by ring,?_⟩
  have u : 0 < top S Q := h.qp.trans_le (le_max_left ..)
  have bound : 16*((k:ℝ)^2*M+impulse k M) ≤ level k M :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_right ..)
  have f : Q < top S Q :=
    lt_of_le_of_lt (le_mul_of_one_le_left h.qp.le (show 1 ≤ level k M from le_max_left ..)) fast
  have eq : size S = top S Q := (max_eq_right (le_of_lt (lt_of_not_ge
    (fun hn : size S ≤ Q => f.ne (max_eq_left hn).symm)))).symm
  obtain ⟨t,ht,i,j,m⟩ := attained S h.kp
  have z := S.norm_u_sub_sq_le_four_H i j t
  rw [m,eq] at z
  obtain ⟨a,ha,_,_,lo,_,_,_⟩ := extrema S
  rw [lo]
  have budget := mul_le_mul_of_nonneg_right (clock k S.hL₀).2.2.1 (sq_nonneg (top S Q))
  have small := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right bound h.qp.le).trans fast.le) u.le
  linarith only [z,budget,small,le_abs_self (S.H_val t-S.H_val a),variation h ha ht]

theorem potential (S : GroupSystem k) (i j : Fin k)
    (sim : S.sim i j) (t : ℝ) : (S.N*S.r i j t)⁻¹ ≤ S.H_val t := by
  have both : ({(i,j),(j,i)} : Finset (Fin k × Fin k)) ⊆ S.simPairs := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact S.mem_simPairs.mpr sim
    · exact S.mem_simPairs.mpr (S.sim_symm sim)
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun q : Fin k × Fin k => (S.r q.1 q.2 t ^ 1)⁻¹) both
    fun q _ _ => inv_nonneg.mpr (pow_nonneg (norm_nonneg (S.x q.1 t-S.x q.2 t)) _)
  have ne : (i,j) ≠ (j,i) := fun h => sim.2 (congrArg Prod.fst h)
  rw [Finset.sum_pair ne] at le
  have lower : (S.r i j t)⁻¹ ≤ S.S_nu 1 t := by
    unfold GroupSystem.S_nu
    simp only [pow_one,show S.r j i t = S.r i j t from norm_sub_rev ..] at le ⊢
    linarith
  rw [GroupSystem.H_val,mul_inv]
  exact (mul_le_mul_of_nonneg_left lower (inv_nonneg.mpr S.hN.le)).trans
    (le_add_of_nonneg_left (by positivity))

end
end CoulombR12.EnergyFloor
