import CoulombR12.PassageDetails.Virial

/-! Both printed inequalities on one interval. They hold even before the interval is chosen short enough for absorption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PassageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open Passages
variable {P : IsolatedPair} {B : Bounds} {a b t s q x y p c d Q M L T : ℝ}
set_option synthInstance.maxSize 8192

def price (B : Bounds) (P : IsolatedPair) (a b : ℝ) :=
  B.M*P.Q*(P.r a + P.r b) + (3*B.M+1)*P.ε₀*P.Q^2*(b-a)

theorem integral (h : Condition B P) (ab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s) :
    (∫ t in a..b, density P t) ≤ price B P a b + P.D₀*potential P a b ∧
    potential P a b ≤ 2*(b-a)*(P.r a+P.r b)^2 + 2*(b-a)^2 * kinetic P a b := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have z : IntervalIntegrable (flux P) volume a b :=
    ((flux_cont P).mono sub).intervalIntegrable_of_Icc ab
  have i : IntervalIntegrable (density P) volume a b :=
    ((mass_cont P).mono sub).intervalIntegrable_of_Icc ab
  let d := (3*B.M+1)*P.ε₀*P.Q^2
  have r : IntervalIntegrable (fun t => P.D₀*P.r t^2) volume a b :=
    (continuousOn_const.mul ((P.r_cont.mono sub).pow 2)).intervalIntegrable_of_Icc ab
  have c : IntervalIntegrable (fun _ : ℝ => d) volume a b := intervalIntegrable_const
  have k := intervalIntegral.integral_mono_on ab i ((z.add c).add r) (fun t ht => cross h (sub ht))
  rw [intervalIntegral.integral_add (z.add c) r,intervalIntegral.integral_add z c,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at k
  have e : (∫ t in a..b, flux P t) ≤ B.M*P.Q*(P.r a+P.r b) :=
    (P.virial_sub_ge ab ha hb).trans (ends h ha hb)
  rw [mul_comm (b-a) d] at k
  exact ⟨k.trans (add_le_add (add_le_add e le_rfl) le_rfl),position P ab ha hb⟩

theorem absorb (h : Condition B P) (ab : a ≤ b)
    (ha : a ∈ Icc 0 P.s) (hb : b ∈ Icc 0 P.s)
    (short : 2*P.D₀*(b-a)^2 ≤ 1/2) :
    (∫ t in a..b, density P t) ≤ 2*price B P a b + 4*P.D₀*(b-a)*(P.r a+P.r b)^2 := by
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨e,u⟩ := integral h ab ha hb
  have v : kinetic P a b ≤ (∫ t in a..b, density P t) := by
    apply intervalIntegral.integral_mono_on ab
      (((P.hv_cont.mono sub).norm.pow 2).intervalIntegrable_of_Icc ab)
      (((mass_cont P).mono sub).intervalIntegrable_of_Icc ab)
    exact fun t ht => le_add_of_nonneg_right (by positivity [P.hN,P.r_pos (sub ht)])
  have k : 0 ≤ kinetic P a b := intervalIntegral.integral_nonneg ab (fun t _ => sq_nonneg _)
  linarith only [e,mul_le_mul_of_nonneg_left u P.hD₀,v,mul_le_mul_of_nonneg_right short k]

end
end CoulombR12.PassageDetails
