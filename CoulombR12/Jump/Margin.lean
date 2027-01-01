import CoulombR12.Jump.Monomials

/-! Explicit power comparison for every summand in the signed estimate, including the two reference losses and at most 300 other masses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
variable {T R s t A C L D a c q M : ℝ} {P : Density T}

namespace Order
def small : ℝ := -(0.0001:ℝ)

theorem removed (a T R C M q : ℝ) (ln : 0 ≤ L) :
    Order small (fun N : ℝ => removal a T R C (roughDelta N) (Route.major L q N)
      (ENNReal.ofReal M)) := by
  have i := logarithms L q ln
  have b := i.mul (coeff (loss a T R C) exponent)
  have c := num M
  exact (((b.mul c).add (c.mul b)).add
    (((i.mul (num (Route.size R))).mul (coeff 2 exponent)).mul c)).weaken
    (by norm_num [small,exponent,logExp,Initial.ud,max_le_iff])

theorem snapshot (P : Density T) (R : ℝ) :
    Order small (fun N : ℝ => nearPrice P R (roughDelta N) (N^snapExp)) :=
  ((reciprocal exponent).mul (ratio (Fork.price (Fork.remainder P) R) snapExp exponent 3 6)).weaken
    (by norm_num [small,exponent,snapExp])

theorem big (K : ℝ) : Order small (fun N : ℝ =>
    ENNReal.ofReal (K * N^jumpExp / (roughDelta N)^19)) := by
  simpa only [pow_one,roughDelta,exponent] using
    (ratio K jumpExp exponent 1 19).weaken (t:=small)
      (by norm_num [small,exponent,jumpExp])

theorem hit (P : Density T) (R A C D M q : ℝ) (ln : 0 ≤ L) :
    Order small (fun N : ℝ => fee P A C D R (roughDelta N) (N^snapExp) (N^jumpExp)
      (Route.major L q N*ENNReal.ofReal (Route.size R)) (ENNReal.ofReal M)) := by
  have y : Order exponent (fun N => ENNReal.ofReal (A*(2*roughDelta N))) := by
    simpa only [mul_assoc,roughDelta,exponent] using coeff (A*2) exponent
  have u := num (Route.size R)
  have b := ((logarithms L q ln).mul u).mul (y.mul u)
  have p := (snapshot P R).mul (num M)
  have j := (big (tariff P R (cap P D C))).mul (num M)
  exact (b.add (p.add ((j.add j).add (j.add j)))).weaken
    (by norm_num [small,exponent,logExp,Initial.ud,max_le_iff])

end Order

def charge (P : Density T) (a A C D R M L q N : ℝ) :=
  removal a T R C (roughDelta N) (Route.major L q N) (ENNReal.ofReal M) +
    Route.major L q N * bill P A C D R (roughDelta N) (N^snapExp) (N^freeExp) (N^jumpExp)
      (Route.gain N) (N^testExp) (Route.major L q N*ENNReal.ofReal (Route.size R)) (ENNReal.ofReal M)

theorem budget (P : Density T) (a A C D R M q : ℝ) (ln : 0 ≤ L) :
    ∀ᶠ N : ℝ in atTop, charge P a A C D R M L q N * ENNReal.ofReal M^300 ≤
      ENNReal.ofReal (Route.gain N) := by
  have i := Order.removed a T R C M q ln
  have j := Order.direct P D (s:=freeExp) (t:= -exponent) le_rfl (by norm_num [exponent])
  have b := Order.hit P R A C D M q ln
  have e := i.add ((Order.logarithms L q ln).mul
    ((j.mul (Order.num M)).add (b.mul (Order.num T))))
  have m := Order.const (ENNReal.ofReal M^300) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have u := (e.mul m).absorb (t:= -Initial.ud)
    (by norm_num [Order.small,logExp,Initial.ud,max_def])
  simpa only [charge,bill,roughDelta,exponent,neg_neg,Route.gain] using u


end
end CoulombR12.Jump
