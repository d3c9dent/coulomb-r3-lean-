import CoulombR12.ClassDetails.Nonisolated

/-! The strict exponent inequalities at a very heavy edge and at a fast nonisolated edge, keeping the denominator in the adjacent tree bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ClassDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}
  {t M R B A c u w T Tbar : ℝ}
set_option synthInstance.maxSize 8192

open Passages LocalEdge Passages.Individual
variable {a b N d X Y : ℝ}

lemma adjacent (np : 0 < N) (above : N^b < X) (tree : X * Y ≤ N^(1+d)) :
    Y ≤ N^(1+d)/X ∧ N^(1+d)/X < N^(1+d-b) := by
  have xp := (Real.rpow_pos_of_pos np _).trans above
  refine ⟨(le_div_iff₀ xp).mpr (by rwa [mul_comm]),?_⟩
  rw [Real.rpow_sub np]
  exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos np _) (Real.rpow_pos_of_pos np _) above

lemma very_heavy (np : 0 < N) (above : N^(7/10:ℝ) < X)
    (tree : X * Y ≤ N^(1+d)) :
    Y ≤ N^(1+d)/X ∧ N^(1+d)/X < N^(3/10+d) ∧
    Real.sqrt (Y/N) ≤ N^(-(7/20:ℝ)+d/2) := by
  have g := adjacent np above tree
  rw [show 1+d-7/10 = 3/10+d by ring] at g
  refine ⟨g.1,g.2,Real.sqrt_le_iff.mpr ⟨Real.rpow_nonneg np.le _,?_⟩⟩
  rw [←Real.rpow_natCast,←Real.rpow_mul np.le,div_le_iff₀ np]
  refine (g.1.trans g.2.le).trans_eq ?_
  nth_rw 3 [← Real.rpow_one N]
  rw [←Real.rpow_add np]
  congr 1
  norm_num
  ring

lemma fast (p : LocalTestParams) (hn : 1 < N) (hq : N^(-p.sigma) < a)
    (hx : N^(1-p.rho) * a^2 < X) (tree : X * Y ≤ N^(1+p.deltaStar)) :
    N^(1-3*p.sigma) < N^(1-p.rho-2*p.sigma) ∧
    N^(1-p.rho-2*p.sigma) < N^(1-p.rho)*a^2 ∧
    Y ≤ N^(1+p.deltaStar)/X ∧ N^(1+p.deltaStar)/X < N^(3*p.sigma+p.deltaStar) ∧
    N^(3*p.sigma+p.deltaStar) ≤ N^(4*p.sigma) := by
  have np := zero_lt_one.trans hn
  have small : N^(1-3*p.sigma) < N^(1-p.rho-2*p.sigma) :=
    Real.rpow_lt_rpow_of_exponent_lt hn (by unfold LocalTestParams.rho;linarith [p.sigma_pos])
  have big : N^(1-p.rho-2*p.sigma) < N^(1-p.rho)*a^2 := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hq (Real.rpow_nonneg np.le _) (by decide : (2:ℕ) ≠ 0))
      (Real.rpow_pos_of_pos np (1-p.rho)))
    rw [←Real.rpow_natCast,←Real.rpow_mul np.le,←Real.rpow_add np]
    congr 1
    norm_num
    ring
  have g := adjacent np ((small.trans big).trans hx) tree
  rw [show 1+p.deltaStar-(1-3*p.sigma) = 3*p.sigma+p.deltaStar by ring] at g
  exact ⟨small,big,g.1,g.2,Real.rpow_le_rpow_of_exponent_le hn.le
    (by linarith [p.deltaStar_le_sigma])⟩

end
end CoulombR12.ClassDetails
