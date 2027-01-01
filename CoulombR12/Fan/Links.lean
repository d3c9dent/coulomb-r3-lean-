import CoulombR12.Fan.Word

/-! Successive integration of the free end, with a separate cost for an exceptional first label. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {μ : Measure PhasePoint} [IsProbabilityMeasure μ]
    {V W I : Set PhasePoint} {E : Set (PhasePoint × PhasePoint)} {K C L₁ : ℝ}

structure Links (μ : Measure PhasePoint) (E : Set (PhasePoint × PhasePoint))
    (V : Set PhasePoint) (K : ℝ) : Prop where
  free_meas : MeasurableSet E
  end_meas : MeasurableSet V
  edge : ∀ z, μ.real {y | (y,z) ∈ E} ≤ K
  right : μ.real V ≤ K
  rate : 0 ≤ K

namespace Links
variable (g : Links μ E V K)
include g

lemma cost (k : ℕ) : (distn μ (k+1)).real (trail E V k) ≤ K^(k+1) := by
  induction k with
  | zero =>
    refine (head μ (trail_meas g.free_meas g.end_meas 0) MeasurableSet.univ
      (fun _ _ => trivial) (C:=K) ?_).trans ?_
    · intro z _
      refine (measureReal_mono ?_).trans g.right
      intro x hx
      simpa only [Fin.cons_zero] using first hx
    · simp
  | succ k ih =>
    refine (head μ (trail_meas g.free_meas g.end_meas (k+1))
      (trail_meas g.free_meas g.end_meas k) (fun _ a => drop a) (C:=K) ?_).trans ?_
    · intro z _
      exact (measureReal_mono (fun _ hx => neighbor hx)).trans (g.edge (z 0))
    · rw [pow_succ K (k+1)]
      exact mul_le_mul_of_nonneg_right ih g.rate

lemma exceptional (m : MeasurableSet I) (f : μ.real I ≤ C) (k : ℕ) :
    (distn μ (k+1)).real (word I E V k) ≤ K^k*C := by
  have cp := measureReal_nonneg.trans f
  cases k with
  | zero =>
    refine (head μ (word_meas m g.free_meas g.end_meas 0) MeasurableSet.univ
      (fun _ _ => trivial) (C:=C) ?_).trans ?_
    · exact fun _ _ => (measureReal_mono fun _ h => prev h).trans f
    · simp
  | succ k =>
    refine (head μ (word_meas m g.free_meas g.end_meas (k+1))
      (trail_meas g.free_meas g.end_meas k) (fun _ a => drop a.2) (C:=C) ?_).trans ?_
    · exact fun _ _ => (measureReal_mono fun _ h => prev h).trans f
    · exact mul_le_mul_of_nonneg_right (g.cost k) cp

end Links

end
end CoulombR12.Fan
