import CoulombR3.Section4.MarginalResidual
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


lemma parameter {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {g : Y → ℝ → Z} (c : Continuous (uncurry g)) (x : Y) : Continuous (g x) :=
  c.comp (continuous_const.prodMk continuous_id)

lemma time_residual (B : ExtendedBackground) (np : 0 < (n:ℝ)) (i : Fin n) (x : Free n) :
    ContinuousOn (Rates.residual B x.val i) (Icc 0 B.T) := by
  have c : Continuous (excess B i x) :=
    parameter (excess_c B np i) x
  have b := intervalIntegral.continuousOn_primitive_interval'
    (c.intervalIntegrable (μ:=volume) 0 B.T) left_mem_uIcc
  rw [uIcc_of_le B.hT.le] at b
  exact b.congr fun _ ht => residual_on B i x ht

lemma time_error (B : ExtendedBackground) (np : 0 < (n:ℝ)) (i : Fin n) (x : Free n) :
    ContinuousOn (Rates.atTime B x.val i) (Icc 0 B.T) := by
  have c : ContinuousOn (fun t => run x.val t i) (Icc 0 B.T) :=
    continuousOn_pi.mp ((run_spec np x.property).2.1.mono Icc_subset_Ici_self) i
  exact (((c.fst.sub (B.hΦ_cont_pos _)).norm).add
    ((c.snd.sub (B.hΦ_cont_vel _)).norm)).add (time_residual B np i x).norm

lemma phase_error (G : Background.Solution a T) (np : 0 < (n:ℝ)) (i : Fin n)
    (ht : t ∈ Icc 0 T) :
    Continuous (fun x : Free n => Rates.atTime G.extended x.val i t) := by
  let : NeZero n := ⟨by exact_mod_cast np.ne'⟩
  have c := (continuous_apply i).comp (fixed_on (s:=safe 0) np (fun _ h => h) ht.1)
  have v : Continuous (fun x : Free n => G.Φ t (x.val i)) :=
    G.joint.comp (continuous_const.prodMk ((continuous_apply i).comp continuous_subtypeVal))
  exact (((c.fst.sub v.fst).norm).add ((c.snd.sub v.snd).norm)).add (residual_c (B:=G.extended) np i ht).norm

lemma error_meas (G : Background.Solution a T) (np : 0 < (n:ℝ)) (i : Fin n) :
    AEMeasurable (fun x => Rates.error G.extended x i) (samples G.extended (Fin n)) := by
  rw [←Measure.restrict_eq_self_of_ae_mem (safe_ae G.extended n)]
  apply aemeasurable_restrict_of_measurable_subtype (open_safe 0).measurableSet
  exact sup_meas (F:=fun x : Free n => Rates.atTime G.extended x.val i)
    (T:=T) (fun _ ht => phase_error G np i ht)
    (fun x => isCompact_Icc.bddAbove_image (time_error G.extended np i x))

lemma error_le (B : ExtendedBackground) (np : 0 < (n:ℝ)) (h : x ∈ safe 0)
    (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    Rates.atTime B x i t ≤ Rates.error B x i :=
  at_le_sup (time_error B np i ⟨x,h⟩) ht

end
end CoulombR3.Section4.Marginal
