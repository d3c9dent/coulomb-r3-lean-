import CoulombR12.CycleMotion.Orbit

/-! Phase differences on any oriented forest preserve product volume, with different forces at the vertices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleMotion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Lag Returns CycleLocal
open Spread (stem stem_cut liftOut lift_mp lift_inj Layout)
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {D : SimpleGraph V}
  {a s t T : ℝ} {P : V → PhasePoint} {u v i j o : V} {τ : V → ℝ}
  {F : FlowData a T} {H : V → Force T} {r : V → V} {S : Finset V}

def diff (F : FlowData a T) (H : V → Force T) (r : V → V) (τ : V → ℝ)
    (P : V → PhasePoint) (i : V) :=
  orbit F.toDensity (H i) (τ i) (P i) - orbit F.toDensity (H (r i)) (τ i) (P (r i))

lemma diff_m (F : FlowData a T) (H : V → Force T) (r : V → V) :
    Measurable (uncurry (diff F H r)) := by
  apply Measurable.of_eval
  intro i
  have m (j : V) : Measurable (fun z : (V → ℝ) × (V → PhasePoint) =>
      orbit F.toDensity (H j) (z.1 i) (z.2 j)) :=
    by
      have h : Measurable (fun z : (V → ℝ) × (V → PhasePoint) => (z.1 i,z.2 j)) := by fun_prop
      exact (orbit_m F.toDensity (H j)).comp h
  exact (m i).sub (m (r i))

theorem forest_mp (F : FlowData a T) (H : V → Force T) (cut : Branches r S) (τ : V → ℝ) :
    MeasurePreserving (patch (diff F H r τ) S) volume volume ∧ Bijective (patch (diff F H r τ) S) := by
  have loc (i : V) (_ : i ∈ S) (p q : V → PhasePoint) (a : p i = q i) (b : p (r i) = q (r i)) :
      diff F H r τ p i = diff F H r τ q i := by rw [diff,diff,a,b]
  have m : Measurable (diff F H r τ) := (diff_m F H r).comp (measurable_const.prodMk measurable_id)
  have d := triangular (μ:=fun _ => volume) m cut loc (by
    intro i hi p
    simp only [diff,update_self,update_of_ne (outer cut i hi)]
    exact (shift_mp (orbit F.toDensity (H (r i)) (τ i) (p (r i)))).comp (forward F (H i) _).1)
    (by
      intro i hi p q e u
      unfold diff at u
      rw [e] at u
      exact (forward F _ _).2.1 (sub_left_inj.mp u))
  refine ⟨d.1,d.2,onto cut loc ?_⟩
  intro i hi p x
  obtain ⟨z,hz⟩ := (forward F (H i) (τ i)).2.2
    (x + orbit F.toDensity (H (r i)) (τ i) (p (r i)))
  exact ⟨z,by simp only [diff,update_self,update_of_ne (outer cut i hi),hz,add_sub_cancel_right]⟩

end
end CoulombR12.CycleMotion
