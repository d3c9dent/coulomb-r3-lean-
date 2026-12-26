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

open Picard.Box

lemma continuous_curve (F : Evolution T) (z : PhasePoint) : Continuous fun r => F.Φ r z :=
  F.joint.comp (continuous_id.prodMk continuous_const)

/-- The derivative at each endpoint is taken from inside the given closed interval. -/
theorem characteristic_ode (h : F.Valid P) (z : PhasePoint) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => F.Φ s z)
      ((F.Φ t z).2,selfField P.f t (F.Φ t z).1) (Icc 0 T) t := by
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have c := (mild P).toBox.vc _ (continuous_curve F z).continuousOn
  have j := c.integrableOn_Icc (μ := volume)
  have m := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem j.aestronglyMeasurable
    (self_mem_nhdsWithin (s:=Icc 0 T) (a:=t))
  have d := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T)
    (j.mono_set (uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht)).intervalIntegrable
    m (c t ht)).const_add z
  exact d.congr (fun _ hs => h.ode _ hs z) (h.ode _ ht z)

lemma within_right (h : F.Valid P) (z : PhasePoint) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s => F.Φ s z) (vector P.f t (F.Φ t z)) (Ici t) t :=
  (characteristic_ode h z (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

def restrictFlow (F : Evolution T) (S : ℝ) : Evolution S := ⟨F.f,F.Φ,F.joint⟩

lemma valid_on (h : F.Valid P) (st : S ≤ T) :
    (restrictFlow F S).Valid (P.shorten st) :=
  ⟨fun _ ht => h.fit _ (Icc_subset_Icc_right st ht),h.start,
    fun _ ht => h.ode _ (Icc_subset_Icc_right st ht),
    fun _ ht => h.volume _ (Icc_subset_Icc_right st ht),
    fun _ ht => h.transport _ (Icc_subset_Icc_right st ht)⟩

/-- No choice of a short-time representative can change the coupled characteristic. -/
theorem characteristic_agrees {H : Evolution S} (h : F.Valid P) (st : S ≤ T)
    (u : H.Valid (P.shorten st)) (ht : t ∈ Icc 0 S) : H.Φ t = F.Φ t := by
  let Q := P.shorten st
  let L : ℝ≥0 := ⟨Box.K Q.c₀ Q.cf,(kp _ _).le⟩
  have l (s : ℝ) (hs : s ∈ Ico 0 S) : LipschitzOnWith L (vector Q.f s) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z _ w _
    rw [dist_eq_norm,dist_eq_norm]
    exact (mild Q).toBox.vlip s (Ico_subset_Icc_self hs) z w
  funext z
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) l
    (continuous_curve H z).continuousOn (fun _ a => within_right u z a) (fun _ _ => trivial)
    (continuous_curve F z).continuousOn (fun _ a => within_right (valid_on h st) z a)
    (fun _ _ => trivial) ((u.start z).trans (h.start z).symm) ht

end
end CoulombR3.Section4.Main
