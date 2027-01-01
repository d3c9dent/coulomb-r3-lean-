import CoulombR12.KeplerVolume.Mesh

/-! Signed-step stability by a discrete Gronwall estimate along a Kepler solution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.KeplerVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {x y : R3} {z w : PhasePoint} {K : KeplerSolution}
  {N h ρ ε η δ s t a b r M C : ℝ} {i m : ℕ} {E : Set PhasePoint}

def shield (K : KeplerSolution) (ρ u : ℝ) :=
  Real.exp ((slope K.N ρ+3)*|u|)

lemma limit_time (a h : ℝ) (m : ℕ) :
    |time a h m - a| = m*|h| := by
  rw [time,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]

lemma induction_bound (ha : a ∈ Icc 0 K.T) (hb : time a h m ∈ Icc 0 K.T)
    (p : 0 < ρ) (lo : ∀ s ∈ Icc 0 K.T, 2*ρ ≤ ‖K.z s‖)
    (ep : 0 < ε) (short : |h| ≤ 1)
    (acc : ∀ t ∈ Icc 0 K.T, ∀ u ∈ Icc 0 K.T, |u-t| = |h| → accurate K t u ε)
    (fit : ε * shield K ρ (time a h m - a) ≤ ρ) (j : i ≤ m) :
    ‖(step K.N h)^[i] (state K a) - state K (time a h i)‖ + ε ≤
      ε * shield K ρ (time a h i - a) := by
  have ok (r : ℕ) (l : r ≤ m) := uIcc_subset_Icc ha hb (between a h l)
  induction i with
  | zero => simp [time,shield]
  | succ i ih =>
    have l := Nat.le_of_succ_le j
    have v := ih l
    have k : ‖(step K.N h)^[i] (state K a) - state K (time a h i)‖ ≤ ρ := by
      refine (le_add_of_nonneg_right ep.le).trans (v.trans (le_trans ?_ fit))
      unfold shield
      rw [limit_time,limit_time]
      have m₀ := slope_nn K.N p
      gcongr
    have e := local_error (ok i l) (ok _ j) p (lo _ (ok _ l)) k ep
      (acc _ (ok _ l) _ (ok _ j) (by rw [diff])) (by rwa [diff])
    rw [diff] at e
    rw [iterate_succ_apply']
    refine e.trans ((mul_le_mul_of_nonneg_right v (Real.exp_pos _).le).trans_eq ?_)
    rw [shield,shield,limit_time,limit_time,mul_assoc,←Real.exp_add]
    push_cast
    ring_nf

end
end CoulombR12.KeplerVolume
