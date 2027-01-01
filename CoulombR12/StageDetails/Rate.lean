import CoulombR12.Insertion.Reference

/-! Exact two logarithmic powers and ordinary-insertion exponents for arbitrary uniform constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Coordinates Passages
open PinMoment (log_budget)
variable {n i j r : ℕ} {w : Coordinates.Range} {B : VlasovBackground}
    {N A a b α σ δ ε η K C g X P E M : ℝ} {p : LocalTestParams}

theorem exponents (w : Coordinates.Range) (r i : ℕ) :
    0 < Scales.lo w r i ∧ Scales.lo w r i < Scales.hi w r i ∧
      Scales.hi w r i < w.σ/2000 := by
  obtain ⟨x,y,_⟩ := Scales.bounds w r i
  refine ⟨x,y,?_⟩
  unfold Coordinates.Range.σ LocalTestParams.chi
  linarith only [Scales.first_upper w r i,w.p.hnu_pos]

lemma multiply {B F Z : ℝ} (b1 : 1 ≤ B) (f1 : 1 ≤ F) (zn : 0 ≤ Z)
    (xb : X ≤ B) (pn : 0 ≤ P) (en : 0 ≤ η)
    (kn : 0 ≤ K) (cn : 0 ≤ C) (pp : P ≤ K*X*F) (ee : η ≤ C*X*F*Z) :
    X*(1+P)*η ≤ (1+K)*C*B^3*F^2*Z ∧ 2*X*(1+P) ≤ 2*(1+K)*B^2*F := by
  have bn := zero_le_one.trans b1
  have fn := zero_le_one.trans f1
  have sum : 1+P ≤ (1+K)*B*F := by
    rw [add_mul,add_mul,one_mul]
    exact add_le_add (one_le_mul_of_one_le_of_one_le b1 f1)
      (pp.trans (by gcongr))
  have u := mul_le_mul xb sum (by positivity) bn
  have v : η ≤ C*B*F*Z := ee.trans (by gcongr)
  refine ⟨(mul_le_mul u v en (by positivity)).trans_eq (by ring),?_⟩
  rw [mul_assoc 2 X]
  exact (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem rate (lp : 1 ≤ Real.log N) (nn : 1 < N) (ha : 0 < a) (hb : a < b)
    (xb : X ≤ N^(a/100)) (pn : 0 ≤ P) (en : 0 ≤ η)
    (kn : 0 ≤ K) (cn : 0 ≤ C)
    (pp : P ≤ K*X*(Real.log N*N^b)) (ee : η ≤ C*X*(Real.log N*N^b)*N^(-σ)) :
    X*(1+P)*η ≤ (1+K)*C*Real.log N^2*N^(3*a/100+2*b-σ) ∧
    2*X*(1+P) ≤ 2*(1+K)*Real.log N*N^(2*a/100+b) := by
  have np := one_pos.trans nn
  have z := multiply (Real.one_le_rpow nn.le (show 0 ≤ a/100 by positivity))
    (one_le_mul_of_one_le_of_one_le lp (Real.one_le_rpow nn.le (ha.trans hb).le))
    (Real.rpow_nonneg np.le (-σ)) xb pn en kn cn pp ee
  constructor
  · refine z.1.trans_eq ?_
    rw [mul_pow,←Real.rpow_mul_natCast np.le (a/100),←Real.rpow_mul_natCast np.le b,
      show 3*a/100+2*b-σ = a/100*((3:ℕ):ℝ)+b*((2:ℕ):ℝ)+ -σ by push_cast;ring,
      Real.rpow_add np,Real.rpow_add np]
    ring
  refine z.2.trans_eq ?_
  rw [←Real.rpow_mul_natCast np.le (a/100),show 2*a/100+b = a/100*((2:ℕ):ℝ)+b by push_cast;ring,
    Real.rpow_add np]
  ring

end
end CoulombR12.StageDetails
