import CoulombR12.SeparatedLaunch.Price

/-! Both N^(-20 ud) and N^(10 ud) times the launch tolerance absorb the two speed losses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SeparatedLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (Pair cost raw raw_m edge active upper keep Borel kept_m Paid)
open FreeLaunch (Rules Target admitted record)
open FreeDwell (cap factor duration tube slab)
open LaunchTest (tolerance)

variable (b₀ : Rules F C n) (i j : Bin n C)

open LaunchPrice (base)
open Initial (ud ud_pos)

def cutoffRadius (N : ℝ) := N^(-10*ud)

lemma savings (n₁ : 1 ≤ (n:ℝ)) :
    0 < cutoffRadius n ∧ (cutoffRadius n)^2 ≤ (cut n)^2 ∧
      (cutoffRadius n)⁻¹ * tolerance n ≤ (cut n)^2 := by
  have p := zero_lt_one.trans_le n₁
  unfold cutoffRadius cut tolerance
  refine ⟨by positivity,pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le n₁ (by linarith [ud_pos])) _,?_⟩
  rw [←Real.rpow_neg p.le,←Real.rpow_add p,←Real.rpow_mul_natCast p.le]
  exact Real.rpow_le_rpow_of_exponent_le n₁ (by norm_num [ud])

lemma absorb (n₁ : 1 ≤ (n:ℝ)) (fi : fine i) (h : R ≤ (cut n)^2) :
    weight i j*R ≤ pay n := by
  have p := zero_lt_one.trans_le n₁
  have b := (LaunchPrice.positive p).1
  have c := (LaunchPrice.positive p).2.1
  have w := j.qp
  have z := j.pp
  have d : cut n * (base n)^2 ≤ i.q*j.p^2*j.q := by
    refine (mul_le_mul fi.1 (pow_le_pow_left₀ b.le j.prod 2) (sq_nonneg _) i.qp.le).trans ?_
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right w.le j.top)
      (mul_nonneg i.qp.le (sq_nonneg _))
  have e : weight i j ≤ (cut n * (base n)^2)⁻¹ :=
    (inv_le_inv₀ (by positivity [i.qp]) (by positivity)).mpr d
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ weight i j by
    unfold weight; positivity [i.qp])).trans
    ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq ?_)
  rw [pay]
  field_simp

def constant (F : FlowData a T) (C : ℝ) :=
  prefactor F C * (4*Real.pi + 8)

lemma constant_nn (F : FlowData a T) (C : ℝ) : 0 ≤ constant F C :=
  mul_nonneg (prefactor_nn F C) (by positivity)

theorem paid (fi : fine i) (x z : PhasePoint) :
    Paid (Icc (-a) T) n (constant F C) (far b₀ i j x z) := by
  obtain ⟨p,q,r⟩ := savings b₀.one
  refine ⟨constant_nn ..,far_m ..,(price b₀ i j p x z).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [bill_eq,constant,mul_assoc _ (4 * Real.pi + 8),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (absorb i j b₀.one fi q) (by positivity))
    (mul_le_mul_of_nonneg_left (absorb i j b₀.one fi r) (by positivity))) (prefactor_nn F C)

end
end CoulombR12.SeparatedLaunch
