import CoulombR3.Section4.UnitsArray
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


open Diagonal

lemma array_rhs (bp : 0 < b) (x : State n) :
    b^3 • array b n (Particles.rhs x) = Particles.rhs (array b n x) := by
  funext i
  change b^3 • phase b ((x i).2,(n:ℝ)⁻¹ • ∑ j, coulombK (diff x i j)) =
    ((phase b (x i)).2,(n:ℝ)⁻¹ • ∑ j, coulombK (diff (array b n x) i j))
  simp only [phase_apply,Prod.smul_mk,array_diff,kernel_scale bp,← Finset.smul_sum]
  rw [smul_smul (b^3) (b^2)⁻¹,show b^3*(b^2)⁻¹ = b by field_simp,
    smul_smul (b^3) b,show b^3*b = b^4 by ring,smul_comm (b^4) (n:ℝ)⁻¹]

lemma array_ode (bp : 0 < b) (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : 0 ≤ t) :
    array b n (run x (b^3*t)) - array b n x =
      ∫ r in (0:ℝ)..t, Particles.rhs (array b n (run x (b^3*r))) := by
  have a : 0 ≤ b^3*t := by positivity
  have i := ContinuousOn.intervalIntegrable_of_Icc (μ:=volume) a
    ((run_spec np hx).2.2.1.mono Icc_subset_Ici_self)
  rw [← map_sub,equation np hx a,time_change i]
  exact intervalIntegral.integral_congr fun r _ => array_rhs bp _

lemma runs_safe (bp : 0 < b) (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : 0 ≤ t) :
    run (array b n x) t = array b n (run x (b^3*t)) := by
  have c : Continuous (fun r : Icc 0 t => b^3*(r:ℝ)) := by fun_prop
  have p : ∀ r : Icc 0 t, 0 ≤ b^3*(r:ℝ) :=
    fun r => mul_nonneg (by positivity) r.property.1
  let w : Path t (State n) :=
    ⟨fun r => array b n (run x (b^3*r)),(array b n).continuous.comp
      ((run_spec np hx).2.1.comp_continuous c p)⟩
  have ok : w ∈ tube (Seg t) (safe 0) := fun r _ => array_safe bp (safe_run np hx (p r))
  have eq : defect ht Particles.rhs w = Orbit.const (Seg t) (array b n x) := by
    apply ContinuousMap.ext
    intro r
    rw [defect,sub_apply,vol_apply,const_at,sub_eq_iff_eq_add',← sub_eq_iff_eq_add]
    change array b n (run x (b^3*r)) - array b n x = _
    rw [array_ode bp np hx r.property.1]
    apply intervalIntegral.integral_congr_Ioo_of_le r.property.1
    intro s hs
    rw [at_curve _ _ (show s ∈ Icc 0 t from ⟨hs.1.le,hs.2.le.trans r.property.2⟩),
      act_apply rhs_smooth.continuousOn ok]
    rfl
  have hy := array_safe bp hx
  have v := defect_inj ht np ok (track_mem _ np hy) (eq.trans (track_eq ht np hy).symm)
  exact ((congrArg (fun f : Path t (State n) => f ⟨t,ht,le_rfl⟩) v).trans
    (track_apply np hy ⟨t,ht,le_rfl⟩)).symm

theorem runs (bp : 0 < b) (x : State n) (ht : 0 ≤ t) :
    run (array b n x) t = array b n (run x (b^3*t)) := by
  by_cases p : 0 < (n:ℝ) ∧ x ∈ safe 0
  · exact runs_safe bp p.1 p.2 ht
  have q : ¬(0 < (n:ℝ) ∧ array b n x ∈ safe 0) := fun a => p ⟨a.1,(safe_iff bp).mp a.2⟩
  rw [run,run,dite_eq_right q,dite_eq_right p]

end
end CoulombR3.Section4.Units
