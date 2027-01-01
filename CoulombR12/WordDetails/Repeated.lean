import CoulombR12.WordDetails.Minimum

/-! The fourfold repeat series and absorption of the marked-cell bill in each artificial stamp bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open Repeat Sync Coordinates Passages
variable {n m J R : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}
    {B : VlasovBackground} {P Q : GroupSystem n} {N A C a b T : ℝ} {r q : ℝ → ℝ}

theorem repeat_sum (z m : ℝ) :
    (∑' r : ℕ, (4*z*m)^r / r.factorial) = Real.exp (4*z*m) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem marked_bin {β γ : ℝ} (ha : 0 < A) (hc : 0 ≤ C) (q : ℝ)
    (pay : β*(J:ℝ) < γ) :
    ∀ᶠ N : ℝ in atTop,
      (C*Real.log N^q*N^β)^J ≤ A*Real.log N*N^γ/⌈Real.log N⌉₊ := by
  filter_upwards [Route.absorb (2/A*C^J) (q*J) (by positivity) pay,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with N h ln np
  have l := one_pos.trans_le ln
  have cp : (0:ℝ) < ⌈Real.log N⌉₊ := l.trans_le (Nat.le_ceil _)
  have cu : (⌈Real.log N⌉₊:ℝ) ≤ 2*Real.log N :=
    by linarith [Nat.ceil_lt_add_one l.le]
  have eq : 2/A*(C*Real.log N^q*N^β)^J ≤ N^γ := by
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast l.le,
      ←mul_assoc,←mul_assoc]
    exact h
  rw [le_div_iff₀ cp]
  exact (mul_le_mul_of_nonneg_left cu (by positivity)).trans
    ((le_of_eq (by field_simp : (C*Real.log N^q*N^β)^J * (2*Real.log N) =
      A*Real.log N*(2/A*(C*Real.log N^q*N^β)^J))).trans (mul_le_mul_of_nonneg_left eq (by positivity)))

theorem cell_sum (B : VlasovBackground) (u : Graph.Settings) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      (C*Real.log n^C*(n:ℝ)^(100*u.ψ))^Pruning.cells B ≤
        u.A*Real.log n*(n:ℝ)^(Graph.inflation B u.ψ)/(blockCount n:ℝ) := by
  have hi : 100*u.ψ*(Pruning.cells B:ℝ) < Graph.inflation B u.ψ := by
    change _ < 100*((Pruning.cells B:ℝ)+1)*(100*u.ψ)
    nlinarith [u.pp,Nat.cast_nonneg (α:=ℝ) (Pruning.cells B)]
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (marked_bin u.ap hc C hi)

end
end CoulombR12.WordDetails
