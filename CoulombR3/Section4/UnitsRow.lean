import CoulombR3.Section4.UnitsVariation
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Units
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution
open Quadratic Averages
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {Q : ClassicalDensity S}
  {F : Evolution T} {G : Evolution S} {ρ σ : Measure PhasePoint} {x₀ y₀ : R3}
  {α β γ θ : ℝ} {g : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}


/-- All four terms of (truebounds), written in the variables of the
global unregularized solution with the original labels. -/
def row (x : State n) (i : Fin n) (T : ℝ) :=
  bulkSupOn (fun t => ‖(run x t i).1‖ + ‖(run x t i).2‖) T +
  bulkTotalVariation (fun t => (run x t i).2) T +
  (∑ j ∈ Finset.univ.erase i, impulse x i j T) +
  sSup {d : ℝ | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T, d = ((n:ℝ) * ‖diff (run x t) i j‖)⁻¹}

lemma original_sum {H : GroupSystem n} (i : Fin n) (a : bulkTrueBounds H T i C) :
    bulkTotalVariation (H.v i) T + ∑ j ∈ Finset.univ.erase i, H.I_int i j (Icc 0 T) ≤ C := by
  have q : 0 ≤ bulkSupOn (fun t => ‖H.x i t‖ + ‖H.v i t‖) T := by
    apply Real.sSup_nonneg
    rintro _ ⟨t,_,rfl⟩
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have r : 0 ≤ bulkMaxPairInverseSep H i T := by
    apply Real.sSup_nonneg
    rintro _ ⟨j,_,t,_,rfl⟩
    exact inv_nonneg.mpr (mul_nonneg H.hN.le (norm_nonneg _))
  have l := a.2
  unfold bulkTrueBoundsLHS at l
  linarith

lemma row_up (B : ExtendedBackground) (jnt : Continuous (uncurry B.Φ))
    (h : Clock b B.T S) (p : Rates.Good B K l ε x)
    (q : (frame (ofBackground B jnt) h).Good η c C (array b n x))
    (cp : 0 < c) (np : 0 < n) (i : Fin n) :
    BoundedVariationOn (fun t => (run (array b n x) t i).2) (Icc 0 S) ∧
      row (array b n x) i S ≤ 2*C + b*K + c⁻¹ := by
  obtain ⟨H,o,w⟩ := p.full
  obtain ⟨a,z⟩ := variation_original o h i (w i).1
  refine ⟨a,?_⟩
  have d : bulkSupOn (fun t => ‖(run (array b n x) t i).1‖ + ‖(run (array b n x) t i).2‖) S
      ≤ 2*C := by
    rw [two_mul]
    exact Energy.sup_le h.stop.le fun t ht =>
      add_le_add ((norm_fst_le _).trans (q.phase t ht i)) (q.speed ht i)
  unfold row
  refine add_le_add ?_ (Real.sSup_le ?_ (by positivity))
  · rw [add_assoc]
    refine add_le_add d ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (original_sum i (w i)) h.pos.le)
    rw [mul_add,Finset.mul_sum]
    refine add_le_add z (Finset.sum_le_sum ?_)
    intro j _
    rw [pair_scale h,impulse_original o]
  · rintro _ ⟨j,ne,t,ht,rfl⟩
    exact inv_anti₀ cp
      ((div_le_iff₀' (show 0 < (n:ℝ) by positivity)).mp (q.apart t ht _ _ ne.symm))

structure Strong (F : Evolution T) (x : State n) (ε c C K : ℝ) : Prop where
  test : F.Good ε c C x
  full : ∀ i, BoundedVariationOn (fun t => (run x t i).2) (Icc 0 T) ∧ row x i T ≤ K
  impulse_test : (∑ i, strongError F x i ^ 2) / n ≤ (n:ℝ)^(-1+ε)

end
end CoulombR3.Section4.Units
