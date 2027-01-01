import CoulombR12.Fan.Links

/-! Estimates for a word with one or more sampled vertices. The ends may coincide when the word has at least two internal labels. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {μ : Measure PhasePoint} [IsProbabilityMeasure μ]
    {V W I : Set PhasePoint} {E : Set (PhasePoint × PhasePoint)} {K C L₁ : ℝ}

namespace Links
variable (g : Links μ E V K)
include g

lemma single (l : MeasurableSet I) (b : μ.real (I ∩ V) ≤ C) :
    (distn μ 1).real (word I E V 0) ≤ C := by
  refine (head μ (word_meas l g.free_meas g.end_meas 0) MeasurableSet.univ
    (fun _ _ => trivial) (C:=C) ?_).trans ?_
  · intro z _
    refine (measureReal_mono ?_).trans b
    intro x hx
    exact ⟨prev hx,by simpa only [Fin.cons_zero] using first hx.2⟩
  · simp

lemma many (l : MeasurableSet I) (w : MeasurableSet W) (cn : 0 ≤ C)
    (fee : μ.real I ≤ K) (rare : μ.real W ≤ C)
    (most : ∀ z ∉ W, μ.real {y | y ∈ I ∧ (y,z) ∈ E} ≤ 7*C) (k : ℕ) :
    (distn μ (k+2)).real (word I E V (k+1)) ≤ 8*C*K^(k+1) := by
  let Q := word I E V (k+1)
  let H := {x : Sample (k+2) | Fin.tail x 0 ∈ W}
  let P := distn μ (k+2)
  have q : MeasurableSet Q := word_meas l g.free_meas g.end_meas _
  have h : MeasurableSet H := w.preimage (measurable_pi_apply (0 : Fin (k+1)).succ)
  have r : P.real (Q ∩ H) ≤ K^k*C*K := by
    refine (head μ (q.inter h) (word_meas w g.free_meas g.end_meas k)
      (fun _ v => ⟨v.2,drop v.1.2⟩) (C:=K) ?_).trans
      (mul_le_mul_of_nonneg_right (g.exceptional w rare k) g.rate)
    intro z _
    refine (measureReal_mono ?_).trans fee
    intro x a
    exact prev a.1
  have e : P.real (Q \ H) ≤ K^(k+1)*(7*C) := by
    let J := trail E V k \ ((fun z : Sample (k+1) => z 0) ⁻¹' W)
    have a : MeasurableSet J := (trail_meas g.free_meas g.end_meas k).diff
      (w.preimage (measurable_pi_apply 0))
    have j : (distn μ (k+1)).real J ≤ K^(k+1) :=
      (measureReal_mono sdiff_subset).trans (g.cost k)
    refine (head μ (q.diff h) a (fun _ v => ⟨drop v.1.2,v.2⟩) (C:=7*C) ?_).trans
      (mul_le_mul_of_nonneg_right j (by positivity))
    intro z hz
    refine (measureReal_mono ?_).trans (most (z 0) hz.2)
    intro y hy
    exact ⟨prev hy.1,neighbor hy.1.2⟩
  have b : Q ⊆ (Q ∩ H) ∪ (Q \ H) :=
    fun _ v => (em _).imp (fun h => ⟨v,h⟩) (fun h => ⟨v,h⟩)
  exact ((measureReal_mono (μ:=P) b).trans (measureReal_union_le ..)).trans
    ((add_le_add r e).trans_eq (by ring))

end Links

end
end CoulombR12.Fan
