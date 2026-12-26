import CoulombR3.Section4.MarginalOnEvent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def gaps (μ ν : Measure X) := {r : ℝ | ∃ A : Set X,
  MeasurableSet A ∧ r = |μ.real A - ν.real A|}

/-- Total variation with the probability convention. -/
def tv (μ ν : Measure X) := sSup (gaps μ ν)

variable {ξ : Measure X} {H J : Set X}

lemma tv_le {ν : Measure X} (b : ∀ A : Set X, MeasurableSet A →
    |μ.real A - ν.real A| ≤ C) : tv μ ν ≤ C := by
  apply csSup_le (show (gaps μ ν).Nonempty from ⟨_,∅,MeasurableSet.empty,rfl⟩)
  rintro _ ⟨A,m,rfl⟩
  exact b A m

lemma tv_swap : tv μ ξ = tv ξ μ := by
  unfold tv gaps
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  exact exists_congr fun A => and_congr_right fun _ => by rw [abs_sub_comm]

lemma map_tv [IsFiniteMeasure μ] [IsFiniteMeasure ξ] {f : X → Y} (mf : Measurable f) :
    tv (μ.map f) (ξ.map f) ≤ tv μ ξ := by
  have d : BddAbove (gaps μ ξ) := by
    refine ⟨μ.real univ + ξ.real univ,?_⟩
    rintro _ ⟨A,_,rfl⟩
    apply (abs_sub ..).trans
    rw [abs_of_nonneg measureReal_nonneg,abs_of_nonneg measureReal_nonneg]
    exact add_le_add (measureReal_mono (subset_univ _)) (measureReal_mono (subset_univ _))
  apply tv_le
  intro A m
  rw [Measure.real,Measure.real,Measure.map_apply mf m,Measure.map_apply mf m]
  exact le_csSup d ⟨_,m.preimage mf,rfl⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]

lemma tv_one (μ ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] :
    tv μ ξ ≤ 1 := by
  apply tv_le
  intro A _
  have u : 0 ≤ μ.real A := measureReal_nonneg
  have v : 0 ≤ ξ.real A := measureReal_nonneg
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ v).trans measureReal_le_one,
    (sub_le_self _ u).trans measureReal_le_one⟩

lemma gap_le (μ ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    (h : MeasurableSet H) :
    |μ.real H - ξ.real H| ≤ tv μ ξ := by
  refine le_csSup ?_ ⟨H,h,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨A,_,rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

lemma tv_nn (μ ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] :
    0 ≤ tv μ ξ := (abs_nonneg _).trans (gap_le μ ξ MeasurableSet.empty)

lemma tv_triangle (μ ξ ζ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    [IsProbabilityMeasure ζ] : tv μ ζ ≤ tv μ ξ + tv ξ ζ := by
  apply tv_le
  exact fun _ h => (abs_sub_le _ (ξ.real _) _).trans (add_le_add (gap_le μ ξ h) (gap_le ξ ζ h))

lemma tv_lower (h : ∀ H, MeasurableSet H → C * μ.real H ≤ ξ.real H) (cp : C ≤ 1) :
    tv μ ξ ≤ 1-C := by
  have a (H : Set X) (m : MeasurableSet H) : μ.real H - ξ.real H ≤ 1-C := by
    have b := mul_le_of_le_one_right (sub_nonneg.mpr cp) (measureReal_le_one (μ:=μ) (s:=H))
    linarith [h H m]
  apply tv_le
  intro H m
  have b := a Hᶜ m.compl
  rw [probReal_compl_eq_one_sub m,probReal_compl_eq_one_sub m] at b
  exact abs_sub_le_iff.mpr ⟨a H m,by linarith⟩

end
end CoulombR3.Section4.Marginal
