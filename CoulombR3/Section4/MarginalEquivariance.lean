import CoulombR3.Section4.MarginalRelabel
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


open Diagonal

lemma relabel_run (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (ht : 0 ≤ t) :
    run (relabel e x) t = relabel e (run x t) := by
  let L : State n →L[ℝ] State n :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let w : Path t (State n) :=
    ⟨fun r => relabel e (run x r), L.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp
        ((run_spec np h).2.1.mono Icc_subset_Ici_self))⟩
  have ok : w ∈ tube (Seg t) (safe 0) := fun r _ => relabel_safe e (safe_run np h r.property.1)
  have eq : defect ht rhs w = Orbit.const (Seg t) (relabel e x) := by
    apply ContinuousMap.ext
    intro r
    rw [defect,sub_apply,vol_apply,const_at,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    change relabel e (run x r) - relabel e x = _
    rw [relabel_ode e np h r.property.1]
    apply intervalIntegral.integral_congr_Ioo_of_le r.property.1
    intro s hs
    rw [at_curve _ _ (show s ∈ Icc 0 t from ⟨hs.1.le,hs.2.le.trans r.property.2⟩),
      act_apply rhs_smooth.continuousOn ok]
    rfl
  have hy := relabel_safe e h
  have v := defect_inj ht np ok (track_mem _ np hy) (eq.trans (track_eq ht np hy).symm)
  exact ((congrArg (fun f : Path t (State n) => f ⟨t,ht,le_rfl⟩) v).trans
    (track_apply np hy ⟨t,ht,le_rfl⟩)).symm

lemma relabel_error (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (B : ExtendedBackground)
    (i : Fin n) : Rates.error B (relabel e x) i = Rates.error B x (e i) := by
  apply congrArg sSup
  apply Set.EqOn.image_eq
  intro t ht
  have a : Rates.residual B (relabel e x) i t = Rates.residual B x (e i) t := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro s hs
    simp only [relabel_run e np h hs.1.le,relabel_rhs,relabel]
  rw [Rates.atTime,Rates.atTime,a,relabel_run e np h ht.1]
  rfl

lemma relabel_label (e : Perm n) (np : 0 < (n:ℝ)) (h : x ∈ safe 0) (B : ExtendedBackground)
    (i : Fin n) : labelSup B (relabel e x) i = labelSup B x (e i) := by
  apply congrArg sSup
  apply Set.EqOn.image_eq
  intro t ht
  dsimp only [labelDist]
  rw [relabel_run e np h ht.1]
  rfl

end
end CoulombR3.Section4.Marginal
