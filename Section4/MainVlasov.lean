import CoulombR3.Section4.MainCharacteristics
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Main
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField MeanField.Evolution InitialWindow Quadratic Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {F : Evolution T} {G : Solution a T} {ρ σ : Measure PhasePoint} {u₀ v₀ x₀ y₀ : R3} {i j₀ : Fin n}

open Picard.Box

/-- Spatial convolution in equation (B), with the spatial argument integrated first. -/
def field (f : ℝ → PhasePoint → ℝ) (t : ℝ) (x : R3) :=
  ∫ y : R3, rho (f t) y • coulombK (x-y)

lemma convolution (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (x : R3) :
    Integrable (fun y => rho (P.f t) y • coulombK (x-y)) ∧
    selfField P.f t x = field P.f t x := by
  let g (z : PhasePoint) := P.f t z • coulombK (x-z.1)
  have j : Integrable g (volume.prod volume) := P.poisson_int ht x
  have e : (fun y => rho (P.f t) y • coulombK (x-y)) =
      fun y : R3 => ∫ v : R3, g (y,v) := by
    funext y
    exact (integral_smul_const _ _).symm
  unfold field
  rw [e]
  exact ⟨j.integral_prod_left,integral_prod g j⟩

def timePart (P : ClassicalDensity T) (t : ℝ) (z : PhasePoint) :=
  -(P.phaseD t z (vector P.f t z))

lemma time_cont (P : ClassicalDensity T) : Tower.S 0 T (timePart P) := by
  rw [Tower.S]
  have c : Continuous (fun p : ℝ × PhasePoint => (p.1,p.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have maps : MapsTo (fun p : ℝ × PhasePoint => (p.1,p.2.1))
      (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun _ h => ⟨h.1,trivial⟩
  have h := P.ce.comp c.continuousOn maps
  have u : Continuous (fun p : ℝ × PhasePoint => p.2.2) := continuous_snd.snd
  have a := u.continuousOn.prodMk h
  have b := (P.phaseC.clm_apply a).neg
  exact b

lemma time_deriv (P : ClassicalDensity T) : Tower.DT T P.f (timePart P) := by
  intro t ht z
  have v := (P.derivative t ht z).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have a : HasFDerivAt (P.f t) ((P.df t z).comp (ContinuousLinearMap.inr ℝ ℝ PhasePoint)) z :=
    (P.derivative t ht z).comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have e := (P.phaseDeriv t (Ioo_subset_Icc_self ht) z).unique a
  refine v.congr_deriv ?_
  rw [timePart,e,eq_neg_iff_add_eq_zero]
  change P.df t z (1,0) + P.df t z (0,vector P.f t z) = 0
  rw [← map_add]
  simpa [vector] using P.vlasov t ht z

/-- The closed-interval differential of the density solves (B) even at t = 0,T.
The displayed sum separates the partial time, position and velocity derivatives. -/
theorem equation_B (P : ClassicalDensity T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ∃ D : (ℝ × PhasePoint) →L[ℝ] ℝ,
      HasFDerivWithinAt (uncurry P.f) D (Icc 0 T ×ˢ univ) (t,z) ∧
      D (1,0) + D (0,z.2,0) + D (0,0,field P.f t z.1) = 0 := by
  have sp := Tower.buildS (n:=0) P.fc P.phaseDeriv (by rw [Tower.S]; exact P.phaseC)
  have a := Tower.total sp (time_cont P) (time_deriv P) (t,z) ⟨ht,trivial⟩
  dsimp only at a
  rw [(P.phaseDeriv t ht z).fderiv] at a
  refine ⟨_,a,?_⟩
  rw [← (convolution P ht z.1).2,← map_add,← map_add]
  simp [Tower.totalMap,timePart,vector]

end
end CoulombR3.Section4.Main
