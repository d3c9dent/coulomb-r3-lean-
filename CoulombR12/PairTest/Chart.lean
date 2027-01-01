import CoulombR12.ContactTube.Independent

/-! Pairing with a velocity test, on the diagonal and at arbitrary rescaled displacements. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
abbrev Pair := PhasePoint × PhasePoint
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}

def gap (q : Pair) := q.1.1 - q.2.1
def diff (A : PhasePoint → R3) (q : Pair) := A q.1 - A q.2
def test (A : PhasePoint → R3) (q : Pair) := ⟪coulombK (gap q),diff A q⟫
def shift (a : Pair) (r : ℝ) (u : Pair) := a+r • u
def ray (d : R3) : Pair := ((d,0),0)

lemma symmetric (A : PhasePoint → R3) (q : Pair) : test A q.swap = test A q := by
  change ⟪coulombK (q.2.1-q.1.1),A q.2-A q.1⟫ = _
  rw [← neg_sub,← neg_sub (A q.1),coulombK_neg,inner_neg_left,inner_neg_right,neg_neg]
  rfl

lemma gap_ray (d : R3) : gap (ray d) = d := sub_zero _

lemma gap_shift (m : gap a = 0) (r : ℝ) (u : Pair) : gap (shift a r u) = r • gap u := by
  change a.1.1+r • u.1.1-(a.2.1+r • u.2.1) = r • (u.1.1-u.2.1)
  rw [add_sub_add_comm,show a.1.1-a.2.1=0 from m,zero_add,smul_sub]

lemma rescale (rp : 0 < r) (x : R3) : coulombK (r • x) = (r^2)⁻¹ • coulombK x := by
  rw [coulombK,coulombK,norm_smul,Real.norm_of_nonneg rp.le,smul_smul,smul_smul,mul_pow,mul_inv]
  congr 1
  field_simp

lemma kernel (m : gap a = 0) (rp : 0 < r) (A : PhasePoint → R3) (u : Pair) :
    r^2 * test A (shift a r u) = ⟪coulombK (gap u),diff A (shift a r u)⟫ := by
  rw [test,gap_shift m,rescale rp,real_inner_smul_left,mul_inv_cancel_left₀ (pow_ne_zero 2 rp.ne')]

lemma gap_cont : Continuous gap := by unfold gap;fun_prop

lemma cont (m : gap q ≠ 0) : ContinuousAt (fun v => coulombK (gap v)) q := by
  have g := gap_cont.continuousAt (x:=q)
  exact ((g.norm.pow 3).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr m))).smul g

lemma diff_cont (v : ContinuousAt A a.1) (w : ContinuousAt A a.2) : ContinuousAt (diff A) a :=
  (v.comp continuousAt_fst).sub (w.comp continuousAt_snd)

lemma test_cont (m : gap a ≠ 0) (v : ContinuousAt A a.1) (w : ContinuousAt A a.2) :
    ContinuousAt (test A) a := (cont m).inner (diff_cont v w)

end
end CoulombR12.PairTest
