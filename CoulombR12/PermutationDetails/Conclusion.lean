import CoulombR12.PermutationDetails.Moment

/-! Recover both energy estimates through random pairing. At n = 1 use the empty potential sum and the one-particle moment bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PermutationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles CoulombR3.Section3
open CoulombR3.Section4.Energy (pe pot link Edge same diag link_m link_nn)
open CoulombR3.Section4.Matching (mean)
open CoulombR3.Section4.Averages (copies mean_second mean_l2 mean_integral)
open CoulombR3.Section4.Marginal (group block Partition group_preserve)
open ProbabilityTheory
variable {n m : ℕ} {x : State n} {i j l k : Fin n} {B : IntervalBackground} {p C : ℝ}
set_option linter.unusedSectionVars false

open Energy
open CoulombR3.Section4.Energy (initial initial_one initial_m pot_nn pot_m lp_integral)

lemma major [NeZero n] (p1 : 1 ≤ p) (h : inside B x) :
    initial x ^ p ≤ (1/2:ℝ)*((2+B.C0^2)^p+(2*pot x)^p) := by
  have l : initial x ≤ (1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x) := by
    unfold initial CoulombR3.Section4.Energy.total
    linarith [kin_cap h]
  have b : ((1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x))^p ≤
      1/2*(2+B.C0^2)^p+1/2*(2*pot x)^p :=
    (convexOn_rpow p1).2 (show 2+B.C0^2 ∈ Ici (0:ℝ) by rw [mem_Ici]; positivity)
      (show 2*pot x ∈ Ici (0:ℝ) from mul_nonneg (by norm_num) (pot_nn x))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  apply (Real.rpow_le_rpow (zero_le_one.trans (initial_one x)) l
    (zero_le_one.trans p1)).trans
  exact b.trans_eq (by ring)

theorem joint_moment (B : IntervalBackground) (p1 : 1 ≤ p) (p3 : p < 3)
    (n : ℕ) [NeZero n] :
    Integrable (fun x => initial x ^ p) (samples B (Fin n)) ∧
    (∫ x, initial x ^ p ∂samples B (Fin n)) ≤ initialCap B p := by
  by_cases hn : 2 ≤ n
  swap
  · have : n = 1 := by have := NeZero.ne n;omega
    subst n
    exact Energy.initial_moment B p1 p3 1
  obtain ⟨i,b⟩ := potential_moment B hn p1 p3
  let v := (2+B.C0^2)^p
  have j := ((integrable_const v).add i).const_mul (1/2:ℝ)
  have h := (inside_ae B n).mono fun _ h => major (p:=p) p1 h
  have g : Integrable (fun x => initial x ^ p) (samples B (Fin n)) :=
    j.mono' ((initial_m n).pow_const p).aestronglyMeasurable
      (h.mono fun x hx => (Real.norm_of_nonneg (Real.rpow_nonneg
        (zero_le_one.trans (initial_one x)) p)).le.trans hx)
  refine ⟨g,(integral_mono_ae g j h).trans ?_⟩
  simp only [integral_const_mul,Pi.add_apply,integral_add (integrable_const _) i,
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl b) (by norm_num)

theorem variance_all (B : IntervalBackground) (n : ℕ) [NeZero n] :
    variance pot (samples B (Fin n)) ≤ momentCap B 2 / n := by
  by_cases hn : 2 ≤ n
  · exact variance_bound B hn
  have : n = 1 := by have := NeZero.ne n;omega
  subst n
  have zero : pot (n:=1) = fun _ => 0 := by
    ext x
    simp [pot,pe]
  rw [zero,variance_eq_integral measurable_const.aemeasurable]
  simp only [integral_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact div_nonneg (zero_le_one.trans (cap_one ..)) (by positivity)

theorem potential (B : IntervalBackground) (n : ℕ) [NeZero n] :
    eLpNorm (fun x => pot x - potF B 0) 2 (samples B (Fin n)) ≤
      ENNReal.ofReal (Real.sqrt (momentCap B 2+(potF B 0)^2) * (n:ℝ)^(-(1/2:ℝ))) := by
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have k : MemLp (fun x => pot x - potF B 0) 2 (samples B (Fin n)) :=
    (pot_l2 B n).sub (memLp_const _)
  have p := zero_lt_one.trans_le np
  have l : 0 ≤ momentCap B 2 := zero_le_one.trans (cap_one ..)
  rw [Real.rpow_neg p.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv,
    ← Real.sqrt_div (by positivity)]
  refine LimitDetails.second ((pot_m n).sub measurable_const) ⟨k.integrable_sq,?_⟩
  rw [LimitDetails.potential_identity,add_div,div_pow]
  exact add_le_add (variance_all B n) (div_le_div_of_nonneg_left (sq_nonneg _) p
    (by rw [sq];exact le_mul_of_one_le_right p.le np))

theorem moment (B : IntervalBackground) (p₁ : 1 ≤ p) (p₃ : p < 3) (n : ℕ) [NeZero n] :
    eLpNorm (fun x => 1+CoulombR3.Section4.Energy.kin x+pot x) (ENNReal.ofReal p) (samples B (Fin n)) ≤
      ENNReal.ofReal ((initialCap B p)^(1/p)) := by
  have pp := zero_lt_one.trans_le p₁
  have eq : (fun x : State n => 1+CoulombR3.Section4.Energy.kin x+pot x) = initial := by
    funext x
    rw [add_assoc]
    rfl
  have a (x : State n) : ‖initial x‖ = initial x :=
    Real.norm_of_nonneg (zero_le_one.trans (initial_one x))
  have ⟨i,c⟩ := joint_moment B p₁ p₃ n
  have m : Integrable (fun x => ‖initial x‖ ^ p) (samples B (Fin n)) := by
    simp_rw [a];exact i
  rw [eq,lp_integral (initial_m n).aemeasurable pp m]
  simp_rw [a]
  have l : 0 ≤ ∫ x, initial x ^ p ∂samples B (Fin n) :=
    integral_nonneg fun _ => Real.rpow_nonneg (zero_le_one.trans (initial_one _)) _
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow l c (by positivity))

end
end CoulombR12.PermutationDetails
