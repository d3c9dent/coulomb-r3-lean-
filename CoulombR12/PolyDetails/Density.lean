import CoulombR3.Section1.Net

/-! The density in the manuscript counts each unordered interacting pair just once. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PolyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}

def density (P : GroupSystem k) (t : ℝ) :=
  ∑ i : Fin k, ∑ j ∈ (P.partners i).filter (fun j => i < j), (P.N * P.r i j t ^ 3)⁻¹

def scaleB (P : GroupSystem k) (a b : ℝ) :=
  1 + P.L₀ + sSup (density P '' Icc a b)

theorem ordered (P : GroupSystem k) (t : ℝ) : pairDensity P t = 2*density P t := by
  let d := fun (i j : Fin k) => if P.sim i j ∧ i < j then (P.N * P.r i j t ^ 3)⁻¹ else 0
  have split (i j : Fin k) :
      (if P.sim i j then (P.N * P.r i j t ^ 3)⁻¹ else 0) = d i j + d j i := by
    by_cases h : P.cls i = P.cls j
    · rcases lt_trichotomy i j with l | l | l
      · simp [d,GroupSystem.sim,h,l,l.ne,l.ne',not_lt_of_ge l.le]
      · subst j
        simp [d,GroupSystem.sim]
      · simp [d,GroupSystem.sim,h,l,l.ne,l.ne',not_lt_of_ge l.le,GroupSystem.r,
          norm_sub_rev (P.x j t) (P.x i t)]
    · simp [d,GroupSystem.sim,h,Ne.symm h]
  have den : density P t = ∑ i, ∑ j, d i j := by
    unfold density
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GroupSystem.partners,Finset.filter_filter,Finset.sum_filter]
    rfl
  have eq : pairDensity P t =
      ∑ i, ∑ j, if P.sim i j then (P.N * P.r i j t ^ 3)⁻¹ else 0 := by
    unfold pairDensity
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GroupSystem.partners,Finset.sum_filter]
    rfl
  rw [eq,den,two_mul]
  simp_rw [split,Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

theorem nonnegative (P : GroupSystem k) (t : ℝ) : 0 ≤ density P t := by
  have h := P.hN
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    inv_nonneg.mpr (mul_nonneg h.le (pow_nonneg (norm_nonneg _) _))

theorem continuous (P : GroupSystem k) : ContinuousOn (density P) P.J := by
  have e : density P = fun t => pairDensity P t / 2 := by
    funext t
    rw [ordered]
    ring
  rw [e]
  exact (pairDensity_continuousOn P).div_const _

end
end CoulombR12.PolyDetails
