import CoulombR12.SecantMass.Holder

/-! Power-sensitive two-term Hölder estimate on an arbitrary common subset. The common factor is kept to the first power. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

lemma thirds (np : 0 < N) (lp : 0 < L) (x y : ℝ) :
    (L*N^x)^(1/3:ℝ)*(L*N^y)^(2/3:ℝ) = L*N^(x/3+2*y/3) := by
  rw [Real.mul_rpow lp.le (Real.rpow_nonneg np.le _),
    Real.mul_rpow lp.le (Real.rpow_nonneg np.le _),
    ←Real.rpow_mul np.le,←Real.rpow_mul np.le,mul_mul_mul_comm,←Real.rpow_add lp,
    ←Real.rpow_add np,show (1/3:ℝ)+2/3 = 1 by norm_num,Real.rpow_one]
  congr 2
  ring

theorem mixed (hn : 1 ≤ N) (lp : 0 < L) (xy : x ≤ y)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (a : A ≤ L*N^x) (b : B ≤ L*N^y) :
    A^(2/3:ℝ)*B^(1/3:ℝ)+A^(1/3:ℝ)*B^(2/3:ℝ) ≤ 2*L*N^(x/3+2*y/3) := by
  have np := zero_lt_one.trans_le hn
  have l : A^(2/3:ℝ)*B^(1/3:ℝ) ≤ (L*N^x)^(2/3:ℝ)*(L*N^y)^(1/3:ℝ) := by gcongr
  have h : A^(1/3:ℝ)*B^(2/3:ℝ) ≤ (L*N^x)^(1/3:ℝ)*(L*N^y)^(2/3:ℝ) := by gcongr
  rw [mul_comm ((L*N^x)^(2/3:ℝ)),thirds np lp] at l
  rw [thirds np lp] at h
  have g := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
    (show y/3+2*x/3 ≤ x/3+2*y/3 by linarith)) lp.le
  linarith

theorem part (hn : 1 ≤ N) (kp : 0 ≤ K) (F : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (lp : 0 < L) (xy : x ≤ y)
    (a : mass N r J ≤ L*N^x) (b : mass N q J ≤ L*N^y) :
    (∫ t in J, secantKernel K N (r t) (q t)) ≤ K*(2*L*N^(x/3+2*y/3)) := by
  have np := zero_lt_one.trans_le hn
  have i : 0 ≤ mass N r J := setIntegral_nonneg me
    (fun t ht => by positivity [F.pos t (l ht)])
  have j : 0 ≤ mass N q J := setIntegral_nonneg me
    (fun t ht => by positivity [G.pos t (m ht)])
  exact (SecantMass.holder np kp F G me l m).trans
    (mul_le_mul_of_nonneg_left (mixed hn lp xy i j a b) kp)

end
end CoulombR12.MixedDetails
