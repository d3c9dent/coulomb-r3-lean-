import CoulombR12.BulkDetails.Gronwall

/-! The strong-neighbor impulse sum with the indicator of a large maximum. In particular it is zero when the row has no strong edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.BulkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem n}
    {R s t a b C D γ β A : ℝ} {i j : Fin n}
    {Ω : Type u} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {ω : Ω}

def strong (B : VlasovBackground) (P : GroupSystem n) (β A : ℝ) (i : Fin n) :=
  bulkStrongNeighbors (bulkStrongGraph P B.T A β) i

def delta (B : VlasovBackground) (β W : ℝ) (n : ℕ) :=
  if (n:ℝ)^β < W then Real.exp (B.L0*B.T) * ((bulkK0 β:ℝ)*bulkTraceConst B β) *
    Real.sqrt (probeLog n * W / (n:ℝ)) else 0

theorem trace (p : IsPhysicalSystem B S ω s P) (np : 3 ≤ n)
    (a : A ≤ 1) (i : Fin n)
    (hcomp : (bulkStrongComponent (bulkStrongGraph P B.T A β) i).card ≤ bulkK0 β)
    (W : ℝ) (maxi : ∀ j, j ≠ i → bulkWeight P B.T A i j ≤ W)
    (est : ∀ j, i ≠ j → P.I_int i j (Icc 0 t) ≤
      bulkTraceConst B β * Real.sqrt (A*probeLog n*bulkWeight P B.T A i j / (n:ℝ))) :
    Real.exp (B.L0*B.T)*impulse P i (strong B P β A i) t ≤ delta B β W n := by
  let G := bulkStrongGraph P B.T A β
  have pn : P.N = n := p.2.2.2.2.1
  have adj (j) (l : j ∈ strong B P β A i) : G.Adj i j :=
    (Finset.mem_filter.mp l).2
  have u (j) (l : j ∈ strong B P β A i) : i ≠ j ∧ (n:ℝ)^β < bulkWeight P B.T A i j := by
    rw [←pn]
    exact adj j l
  have lc : (strong B P β A i).card ≤ bulkK0 β := by
    refine (Finset.card_le_card ?_).trans hcomp
    exact fun j l => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(adj j l).reachable⟩
  unfold delta
  split
  · next q =>
    have hp := bulkTraceConst_pos B β
    have lp := probeLog_pos (show 1 < n by omega)
    have wp := (Real.rpow_nonneg (Nat.cast_nonneg n) β).trans q.le
    have b : impulse P i (strong B P β A i) t ≤
        (bulkK0 β:ℝ) * (bulkTraceConst B β * Real.sqrt (probeLog n * W / (n:ℝ))) := by
      let z := bulkTraceConst B β * Real.sqrt (probeLog n * W / (n:ℝ))
      refine le_trans (b:=∑ _ ∈ strong B P β A i, z) ?_ ?_
      · refine Finset.sum_le_sum fun j hj => (est j (u j hj).1).trans ?_
        have jn := (Real.rpow_nonneg (Nat.cast_nonneg n) β).trans (u j hj).2.le
        have m := maxi j (u j hj).1.symm
        dsimp [z]
        gcongr
        exact mul_le_of_le_one_left lp.le a
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lc) (by dsimp [z]; positivity)
    exact (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq (by ring)
  next q =>
    have e : strong B P β A i = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      exact q ((u j hj).2.trans_le (maxi j (u j hj).1.symm))
    simp [impulse,e]

end
end CoulombR12.BulkDetails
