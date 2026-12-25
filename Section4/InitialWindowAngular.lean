import CoulombR3.Section4.InitialWindowPolar
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.InitialWindow
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField Metric
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {P : ClassicalDensity T} {A M H V F : ℝ} {u₀ v₀ : R3}
  {g : PhasePoint → ℝ} {L₀ : PhasePoint → PhasePoint →L[ℝ] ℝ}


variable {f : R3 → R3}

def angular (f : R3 → R3) (u : R3) (r : ℝ) (θ : Sphere₂) :=
  ⟪(θ:R3),u⟫ • f (r • (θ:R3))

def flux (f : R3 → R3) (u : R3) (r : ℝ) :=
  r^2 • ∫ θ : Sphere₂, angular f u r θ ∂surface

lemma angular_joint (h : ∀ x ≠ 0, ContinuousAt f x) (u : R3) {r : ℝ} (hr : 0 < r)
    (θ : Sphere₂) : ContinuousAt (uncurry (angular f u)) (r,θ) := by
  have n : r • (θ:R3) ≠ 0 := norm_pos_iff.mp (by rwa [radial_norm θ hr.le])
  have g : Continuous (fun p : ℝ × Sphere₂ => p.1 • (p.2:R3)) := by fun_prop
  have v : ContinuousAt (fun p : ℝ × Sphere₂ => f (p.1 • (p.2:R3))) (r,θ) :=
    ContinuousAt.comp (f:=fun p : ℝ × Sphere₂ => p.1 • (p.2:R3))
      (g:=f) (x:=(r,θ)) (h _ n) g.continuousAt
  have e : Continuous (fun p : ℝ × Sphere₂ => ⟪(p.2:R3),u⟫) := by fun_prop
  exact e.continuousAt.smul v

lemma flux_cont (h : ∀ x ≠ 0, ContinuousAt f x) (u : R3) :
    ContinuousOn (flux f u) (Ioi 0) := by
  intro r hr
  have rp : 0 < r := hr
  let J := Icc (r/2) (r+1)
  have pos {y} (hy : y ∈ J) := (half_pos rp).trans_le hy.1
  have c : ContinuousOn (uncurry (angular f u)) (J ×ˢ univ) :=
    fun p hp => (angular_joint h u (pos hp.1) p.2).continuousWithinAt
  have k : IsCompact (J ×ˢ (univ : Set Sphere₂)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn c
  have j : ContinuousOn (fun y => ∫ θ : Sphere₂, angular f u y θ ∂surface) J := by
    refine continuousOn_of_dominated (bound:=fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro y hy
      have co : Continuous (angular f u y) := by
        have i : Continuous (fun θ : Sphere₂ => (y,θ)) := by fun_prop
        exact continuous_iff_continuousAt.mpr fun θ =>
          ContinuousAt.comp (f:=fun θ : Sphere₂ => (y,θ)) (g:=uncurry (angular f u))
            (x:=θ) (angular_joint h u (pos hy) θ) i.continuousAt
      exact co.aestronglyMeasurable
    · exact fun y hy => Eventually.of_forall fun θ => hC (y,θ) ⟨hy,trivial⟩
    · refine Eventually.of_forall fun θ => ?_
      have i : Continuous (fun y : ℝ => (y,θ)) := by fun_prop
      change ContinuousOn (uncurry (angular f u) ∘ (fun y : ℝ => (y,θ))) J
      exact c.comp i.continuousOn (fun _ a => ⟨a,trivial⟩)
  have l : J ∈ 𝓝 r := Icc_mem_nhds (half_lt_self rp) (by linarith)
  have a : Continuous (fun r : ℝ => r^2) := by fun_prop
  exact (a.continuousAt.smul (j.continuousAt l)).continuousWithinAt

end
end CoulombR3.Section4.InitialWindow
