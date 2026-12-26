import CoulombR3.Section4.MarginalRate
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


abbrev Free (n : ℕ) := {x : State n // x ∈ Particles.safe 0}

def clip (B : ExtendedBackground) (s : ℝ) : Seg B.T :=
  ⟨max 0 (min B.T s),le_max_left ..,max_le B.hT.le (min_le_left ..)⟩

lemma clip_c (B : ExtendedBackground) : Continuous (clip B) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clip_eq (ht : t ∈ Icc 0 B.T) : (clip B t).val = t := by
  simp [clip,min_eq_right ht.2,max_eq_right ht.1]

lemma safe_track (np : 0 < (n:ℝ)) (ht : 0 ≤ T) :
    Continuous fun x : Free n => track T x.val :=
  continuous_iff_continuousAt.mpr fun x =>
    (smooth_track ht np x.property).1.continuousAt.comp_of_eq continuous_subtypeVal.continuousAt rfl

def states (B : ExtendedBackground) (x : Free n) (t : ℝ) :=
  run x.val (clip B t).val

lemma states_c (B : ExtendedBackground) (np : 0 < (n:ℝ)) :
    Continuous (uncurry (states (n:=n) B)) := by
  have u := ((safe_track np B.hT.le).comp (continuous_fst (Y:=ℝ))).eval
    ((clip_c B).comp continuous_snd)
  exact u.congr fun p => track_apply np p.1.property (clip B p.2)

def excess (B : ExtendedBackground) (i : Fin n) (x : Free n) (t : ℝ) :=
  (rhs (states B x t) i).2 - B.E (clip B t) (states B x t i).1

lemma excess_c (B : ExtendedBackground) (np : 0 < (n:ℝ)) (i : Fin n) :
    Continuous (uncurry (excess B i)) := by
  have c := states_c B np
  have h := rhs_smooth.continuousOn.comp_continuous c
    (fun p => safe_run np p.1.property (clip B p.2).property.1)
  have r := B.hE_cont.comp_continuous
    (((clip_c B).subtypeVal.comp continuous_snd).prodMk ((continuous_apply i).comp c).fst)
    (fun p => ⟨(clip B p.2).property,trivial⟩)
  exact ((continuous_apply i).comp h).snd.sub r

lemma residual_on (B : ExtendedBackground) (i : Fin n) (x : Free n)
    (ht : t ∈ Icc 0 B.T) :
    Rates.residual B x.val i t = ∫ u in (0:ℝ)..t, excess B i x u := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  simp only [excess,states,clip_eq (B:=B) (t:=u) ⟨hu.1.le,hu.2.le.trans ht.2⟩]

lemma residual_c (np : 0 < (n:ℝ)) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    Continuous fun x : Free n => Rates.residual B x.val i t := by
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (excess_c B np i) 0 t).congr ?_
  exact fun _ => (residual_on B i _ ht).symm

end
end CoulombR3.Section4.Marginal
