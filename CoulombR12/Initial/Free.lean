import CoulombR12.Initial.Forecast
import CoulombR12.Exceptional.PhysicalTargets

/-! The actual independent launch curve is in the compact class,
including the constant extension used away from [0,T]. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.Stop (Decay)
namespace CoulombR12.Initial
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C A ψ c β γ r v s t Q p a b L D : ℝ} {x z : PhasePoint}
open Passages.Marks
variable {E : Set Pair} {U : Set PhasePoint}

open Passages Returns
open CoulombR3.Section2.Background
variable {T R d η ε g : ℝ} {F : FlowData a T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
open Exceptional Exceptional.Application
variable {P : Density T}

theorem at_clip (P : Density T) (t : ℝ) (z : PhasePoint) (tn : 0 ≤ T) :
    LaunchTest.ordinary P z t = free P 0 z (Density.clip tn t) := by
  change (P.move 0 t z).1 = (P.move 0 (Density.clip tn t) z).1
  simp only [Density.move,dite_eq_left tn,Density.clip_eq tn (Density.clip tn t).property]

theorem independent_good (P : Density T) (tn : 0 ≤ T) (hz : ‖z‖ ≤ L)
    (d : domainSize P L ≤ D) (dp : domainSize P (domainSize P L) ≤ D)
    (dn : 0 ≤ D) (pn : 0 ≤ p) {k : ℕ} (kn : 1 ≤ k) :
    LaunchTest.ordinary P z ∈ good P D p k := by
  have hs := left_mem_Icc.mpr tn
  obtain ⟨Y,h,e⟩ := continuous_trace tn (flight_part P hs hz (Subset.rfl : Icc 0 T ⊆ Icc 0 T))
  have eq (t : ℝ) : LaunchTest.ordinary P z t = Y (Density.clip tn t) :=
    (at_clip P t z tn).trans (e (Density.clip tn t).property).symm
  have u : LaunchTest.ordinary P z ∈ curves D := by
    refine ⟨fun t => (congrArg norm (eq t)).le.trans ((h.1 _).trans d),?_⟩
    intro t s
    rw [eq t,eq s]
    refine (h.2 _ _).trans ((mul_le_mul_of_nonneg_right d dist_nonneg).trans ?_)
    rw [Real.dist_eq,Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (clip_dist tn t s) dn
  have ag : EqOn (LaunchTest.ordinary P z) (free P 0 z) (Icc 0 T) := fun _ _ => rfl
  refine join P u (A:=0) le_rfl dp (by rw [zero_mul]; positivity)
    (ι:=Fin 1) (by simpa using kn) (fun _ => 0) (fun _ => T) (fun _ => ⟨le_rfl,tn,le_rfl⟩)
    ?_ (fun _ => agrees_free hs hz le_rfl Subset.rfl tn ag)
  simp only [iUnion_const, times,measureReal_restrict_apply measurableSet_Icc.compl,
    compl_inter_self,measureReal_empty]
  positivity

def ud : ℝ := 0.000000000000001
def regularity : ℝ := 0.000000000001

theorem ud_pos : 0 < ud := by unfold ud; norm_num
theorem regularity_pos : 0 < regularity := by unfold regularity; norm_num
theorem spare : 10*ud ≤ regularity := by unfold ud regularity; norm_num

end
end CoulombR12.Initial
