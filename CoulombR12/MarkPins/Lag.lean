import CoulombR12.MarkPins.Signal

/-! A time-integrated launch event at a separate pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move
open LaunchTest (translate event ordinary)
open Exceptional (contacts)

/-- At least one of the two required visits survives at fixed lag from an
arbitrary measuring time. The two times may depend on the completion. -/
lemma distant (h : signal F J P w z) (u : ℝ) :
    w ∈ enlarged J P ∧ ∃ t ∈ Icc 0 T, lag F/2 ≤ |t-u| ∧
     dist (F.toDensity.move 0 t w).1 (F.toDensity.move 0 t z).1 ≤ widen F P := by
  obtain ⟨x,y,⟨i,_,s,hs,t,ht,g,b,c⟩,l,r⟩ := h
  refine ⟨⟨x,i,l⟩,?_⟩
  rcases le_or_gt (lag F/2) |t-u| with f|f
  · refine ⟨t,ht,f,?_⟩
    simpa only [Chart.gap,Force.zero_go] using perturb ht c l r
  have v := abs_sub_le t u s
  rw [abs_sub_comm u s] at v
  exact ⟨s,hs,by linarith only [v,g,f],by
    simpa only [Chart.gap,Force.zero_go] using perturb hs b l r⟩

def velocity (F : FlowData a T) (z : PhasePoint) (t : ℝ) := (F.toDensity.move 0 t z).2

lemma meas_velocity (F : FlowData a T) (z : PhasePoint) : Measurable (velocity F z) :=
  (F.toDensity.curve_cont 0 z).snd.measurable

def accepted (F : FlowData a T) (K' : Set PhasePoint) (n : ℕ) (z : PhasePoint) :=
  LaunchTest.translate (velocity F z) ⁻¹' event F.toDensity K' (lag F/2) (probe n) T
    (ordinary F.toDensity z) (ordinary F.toDensity z)

end
end CoulombR12.MarkPins
