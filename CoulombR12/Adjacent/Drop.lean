import CoulombR3.Section1.Defs

/-! A telescoping majorant for both sides of the shared-speed transition. It works on any starting dyadic scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Adjacent
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a d D u r s h j P : ℝ}

def price (a d : ℝ) := d * min 1 ((a/d)^(3/2:ℝ))

def potential (a d : ℝ) :=
  if d ≤ a then 2*d else 8*a - 4*a*Real.sqrt (a/d)

lemma pos (p : 0 < a) (q : 0 < d) : 0 ≤ price a d := by
  unfold price
  positivity

lemma small (p : 0 < a) (q : a < d) : Real.sqrt (a/d) ≤ 1 := by
  have m := p.trans q
  exact Real.sqrt_le_one.mpr ((div_le_one m).mpr q.le)

lemma bounds (p : 0 < a) (q : 0 < d) :
    0 ≤ potential a d ∧ potential a d ≤ 8*min d a := by
  unfold potential
  split_ifs with z
  · rw [min_eq_left z]
    constructor <;> linarith
  rw [min_eq_right (le_of_not_ge z)]
  have r := small p (not_le.mp z)
  constructor
  · nlinarith
  exact sub_le_self _ (by positivity)

lemma upper (p : 0 < a) (q : 0 < d) :
    price a d ≤ a*Real.sqrt (a/d) := by
  have z : (a/d)^(3/2:ℝ) = (a/d)*Real.sqrt (a/d) := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,
      Real.rpow_add (by positivity),Real.rpow_one,Real.sqrt_eq_rpow]
  rw [price,z]
  exact (mul_le_mul_of_nonneg_left (min_le_right ..) q.le).trans_eq
    (by rw [←mul_assoc,mul_div_cancel₀ _ q.ne'])

lemma drop (p : 0 < a) (q : 0 < d) :
    price a d + potential a (d/2) ≤ potential a d := by
  rcases le_or_gt d a with l|l
  · rw [potential,potential,ite_eq_left l,ite_eq_left (show d/2 ≤ a by linarith)]
    have h : price a d ≤ d := mul_le_of_le_one_right q.le (min_le_left ..)
    linarith
  have f := upper p q
  rw [potential,potential,ite_eq_right l.not_ge]
  rcases le_or_gt (d/2) a with e|e
  · rw [ite_eq_left e]
    have i := mul_le_of_le_one_right p.le (small p l)
    linarith
  rw [ite_eq_right e.not_ge,show a/(d/2) = 2*(a/d) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have b : (5/4:ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ a*Real.sqrt (a/d) by positivity)
  linarith

end
end CoulombR12.Adjacent
