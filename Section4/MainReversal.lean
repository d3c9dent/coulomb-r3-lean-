import CoulombR3.Section4.InitialWindowTheorem
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

/-- Velocity reversal on every label. Positions, and hence the safe set, are unchanged. -/
def reverseV (n : ℕ) : State n →L[ℝ] State n where
  toFun x i := ((x i).1,-(x i).2)
  map_add' x y := by funext i; simp [add_comm]
  map_smul' c x := by funext i; simp
  cont := by fun_prop

lemma reverse_twice (x : State n) : reverseV n (reverseV n x) = x := by
  funext i
  change ((x i).1,- -(x i).2) = _
  simp

lemma reverse_safe (h : x ∈ Particles.safe 0) : reverseV n x ∈ Particles.safe 0 :=
  fun _ _ e => h _ _ e

lemma reverse_rhs (x : State n) :
    reverseV n (Particles.rhs x) = -Particles.rhs (reverseV n x) := by
  funext i
  change ((x i).2,-((n:ℝ)⁻¹ • ∑ j, coulombK (diff x i j))) =
    (- -(x i).2,-((n:ℝ)⁻¹ • ∑ j, coulombK (diff x i j)))
  rw [neg_neg]

/-- Two-sided trajectory, literally the orbit used by the probability estimates for t ≥ 0. -/
def motion (x : State n) (t : ℝ) : State n :=
  if 0 ≤ t then run x t else reverseV n (run (reverseV n x) (-t))

lemma forward (x : State n) (h : 0 ≤ t) : motion x t = run x t := ite_eq_left h

lemma backward (hn : 0 < (n:ℝ)) (hx : x ∈ Particles.safe 0) (ht : t ≤ 0) :
    motion x t = reverseV n (run (reverseV n x) (-t)) := by
  rcases ht.eq_or_lt with rfl|h
  · rw [forward x le_rfl,neg_zero,(run_spec hn hx).1,
      (run_spec hn (reverse_safe hx)).1,reverse_twice]
  exact ite_eq_right h.not_ge

lemma right_derivative (hn : 0 < (n:ℝ)) (hx : x ∈ Particles.safe 0) (ht : 0 ≤ t) :
    HasDerivWithinAt (motion x) (Particles.rhs (motion x t)) (Ici 0) t := by
  rw [forward x ht]
  exact ((run_spec hn hx).2.2.2 t ht).1.congr (fun _ h => forward _ h) (forward _ ht)

lemma left_derivative (hn : 0 < (n:ℝ)) (hx : x ∈ Particles.safe 0) (ht : t ≤ 0) :
    HasDerivWithinAt (motion x) (Particles.rhs (motion x t)) (Iic 0) t := by
  have d := ((run_spec hn (reverse_safe hx)).2.2.2 (-t) (neg_nonneg.mpr ht)).1
  have r := d.scomp t (hasDerivAt_neg t).hasDerivWithinAt
    (show MapsTo Neg.neg (Iic (0:ℝ)) (Ici 0) from fun s h => show 0 ≤ -s from neg_nonneg.mpr (show s ≤ 0 from h))
  have a := (reverseV n).hasFDerivAt.comp_hasDerivWithinAt t r
  rw [neg_one_smul,map_neg,reverse_rhs,neg_neg] at a
  rw [backward hn hx ht]
  exact a.congr (fun _ h => backward hn hx h) (backward hn hx ht)

lemma derivative (hn : 0 < (n:ℝ)) (hx : x ∈ Particles.safe 0) (t : ℝ) :
    HasDerivAt (motion x) (Particles.rhs (motion x t)) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (left_derivative hn hx h.le).hasDerivAt (Iic_mem_nhds h)
  · have u := (left_derivative hn hx le_rfl).union (right_derivative hn hx le_rfl)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at u
  exact (right_derivative hn hx h.le).hasDerivAt (Ici_mem_nhds h)

end
end CoulombR3.Section4.Main
