import CoulombR12.Fan.Prices

/-! All encounter prices can be met simultaneously, uniformly in the prefix length and the paths. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

theorem prices (B : IntervalBackground) (rn : 0 ≤ R) :
    ∀ᶠ n in atTop, Prices B R n := by
  have o := unitCost_nn B rn
  have j := near_nn B rn
  have z (x : ℝ) (e : x < -1-ud) (C : ℝ) := absorb C e
  have cmp (x : ℝ) (e : x < -1+η) (C : ℝ) := absorb C e
  let u := -(1/2:ℝ)+3*γ₀
  let p := -1/2+2*ud
  filter_upwards [eventually_ge_atTop (1:ℕ),
    absorb 5 (show u < p + -ud by norm_num [u,p,γ₀,ud]),
    absorb 4 (show p < -0.36 by norm_num [p,ud]),
    cmp (-1-ud) (by norm_num [ud,η]) 2,
    cmp (u*2) (by norm_num [u,γ₀,η]) (4*unitCost B R),
    z (u*2+ -ud*2) (by norm_num [u,γ₀,ud]) (2*unitCost B R),
    z (p*2+ -0.01) (by norm_num [p,ud]) (2*nearCoeff B R),
    z (p*4+ -(-0.36*3)+ -0.18) (by norm_num [p,ud]) (midCoeff B R),
    z (p*4+ -(-0.18*3)) (by norm_num [p,ud]) (midCoeff B R),
    z (p*2+ -0.000000000001) (by norm_num [p,ud]) (remoteCoeff B R),
    absorb (cubic B*(3*swept R)^3)
      (show -0.36*3 < -0.01+(-1-ud) by norm_num [ud])] with n hn f r a c d e g h y w
  have l : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le l
  have k := cut_le l
  have m := (square_root l).trans (pow_le_one₀ (cut_pos np).le k)
  have pq := radius_small l
  refine ⟨l,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [radius,cut,←Real.rpow_add np]; exact f
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact r
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact a
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine le_trans ?_ c
    rw [show u*2 = u*(↑(2:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast np.le]
    have i := mul_le_mul_of_nonneg_left (show Real.sqrt (scale n)+1^2 ≤ 2 by linarith)
      (show 0 ≤ unitCost B R*scale n^2 by positivity)
    refine (mul_le_mul_of_nonneg_right i (by norm_num : (0:ℝ)≤2)).trans_eq ?_
    change _ = 4 * unitCost B R * scale n ^ 2
    ring
  · refine (mul_le_mul_of_nonneg_left (add_le_add_left (square_root l) _)
      (show 0 ≤ unitCost B R*scale n^2 by positivity)).trans (le_trans ?_ d)
    rw [show u*2+ -ud*2 = u*(↑(2:ℕ):ℝ)+ -ud*(↑(2:ℕ):ℝ) by norm_num,
      Real.rpow_add np,Real.rpow_mul_natCast np.le,Real.rpow_mul_natCast np.le]
    change _ ≤ 2*unitCost B R*(scale n^2*cut n^2)
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (add_le_add_right pq _)
      (show 0 ≤ nearCoeff B R*radius n^2 by positivity)).trans (le_trans ?_ e)
    rw [show p*2+ -0.01 = p*(↑(2:ℕ):ℝ)+ -0.01 by norm_num,Real.rpow_add np,
      Real.rpow_mul_natCast np.le]
    change _ ≤ 2*nearCoeff B R*(radius n^2*allowance n)
    exact le_of_eq (by ring)
  · simp only [radius,short,medium,smallCost,←Real.rpow_mul_natCast np.le,←Real.rpow_neg np.le,
      mul_assoc,←Real.rpow_add np,Nat.cast_ofNat]
    simpa only [add_assoc,p,mul_assoc] using g
  · simp only [radius,medium,smallCost,←Real.rpow_mul_natCast np.le,←Real.rpow_neg np.le,
      mul_assoc,←Real.rpow_add np,Nat.cast_ofNat]
    exact h
  · simp only [radius,LaunchTest.tolerance,smallCost,←Real.rpow_mul_natCast np.le,
      mul_assoc,←Real.rpow_add np,Nat.cast_ofNat]
    exact y
  · rw [scope,mul_pow,←mul_assoc,short,←Real.rpow_mul_natCast np.le,
      allowance,smallCost,←Real.rpow_add np]
    simp only [Nat.cast_ofNat]
    exact w

end
end CoulombR12.Fan
