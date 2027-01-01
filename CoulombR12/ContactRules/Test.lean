import CoulombR12.ContactRules.Support

/-! An edgewise choice of whether to drop the velocity constraint when q equals one. The enlarged constant is independent of the scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ContactRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def integrand (skip : Bool) (C p q : ℝ) (X V Z U : ℝ → R3) (t : ℝ) :=
  if ‖X t-Z t‖ ≤ C*p ∧ ((skip = true ∧ q = 1) ∨ ‖V t-U t‖ ≤ C*q)
  then ENNReal.ofReal ((p^3*q)⁻¹) else 0

def test (J : Set ℝ) (skip : Bool) (C p q : ℝ) (X V Z U : ℝ → R3) :=
  ∫⁻ t in J, integrand skip C p q X V Z U t

theorem exact_test : test J false C p q X V Z U = WTest J C p q X V Z U := by
  simp only [test,WTest,integrand,WIntegrand,Bool.false_eq_true,false_and,false_or]

theorem unit_test : test J true C p 1 X V Z U =
    ∫⁻ t in J, if ‖X t-Z t‖ ≤ C*p then ENNReal.ofReal ((p^3)⁻¹) else 0 := by
  simp [test,integrand]

theorem point (pp : 0 < p) (qp : 0 < q) (a : Matches B J skip q V V')
    (b : Matches B J skip q U U') (ht : t ∈ J) :
    integrand skip C p q X V Z U t ≤ WIntegrand (enlarge B C) p q X V' Z U' t := by
  unfold integrand
  split
  case isFalse => exact bot_le
  case isTrue h =>
    have c : C ≤ enlarge B C := le_max_left ..
    have k : ‖V' t-U' t‖ ≤ enlarge B C*q := by
      unfold Matches at a b
      by_cases u : skip = true ∧ q = 1
      · rw [ite_eq_left u] at a b
        rw [u.2,mul_one]
        exact (norm_sub_le ..).trans ((add_le_add (a t ht) (b t ht)).trans
          ((two_mul _).symm.trans_le (le_max_right ..)))
      · rw [ite_eq_right u] at a b
        rw [a,b]
        exact (h.2.resolve_left u).trans (mul_le_mul_of_nonneg_right c qp.le)
    exact le_of_eq (ite_eq_left ⟨h.1.trans (mul_le_mul_of_nonneg_right c pp.le),k⟩).symm

theorem dominate (m : MeasurableSet J) (pp : 0 < p) (qp : 0 < q)
    (a : Matches B J skip q V V') (b : Matches B J skip q U U') :
    test J skip C p q X V Z U ≤ WTest J (enlarge B C) p q X V' Z U' := by
  exact lintegral_mono_ae ((ae_restrict_iff' m).mpr
    (Eventually.of_forall fun _ ht => point pp qp a b ht))

end
end CoulombR12.ContactRules
