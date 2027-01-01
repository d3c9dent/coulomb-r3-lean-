import CoulombR12.Markers.Centers

/-! A measure-preserving isometry sends each occupied point into the closed support bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

/-- Trivial symmetry in the full group of Euclidean isometries. -/
def Trivial (μ : Measure R3) : Prop :=
  ∀ U : R3 ≃ᵢ R3, Measure.map U μ = μ → ∀ x, U x = x

def Asymmetric (p : PhasePoint → ℝ) :=
  Trivial (Measure.map Prod.fst (phaseDensity p)) ∧
  Trivial (Measure.map Prod.snd (phaseDensity p))

lemma maps (c : Continuous p) (d : Continuous π) (K : Set R3) (k : IsClosed K)
    (h : ∀ z, p z ≠ 0 → π z ∈ K)
    (e : Measure.map U (Measure.map π (phaseDensity p)) = Measure.map π (phaseDensity p))
    (z : PhasePoint) (nz : 0 < p z) : U (π z) ∈ K := by
  have m : Measurable (fun z => ENNReal.ofReal (p z)) := c.measurable.ennreal_ofReal
  have a : Measure.map π (phaseDensity p) Kᶜ = 0 := by
    rw [Measure.map_apply d.measurable k.measurableSet.compl,phaseDensity,
      withDensity_apply_eq_zero m]
    have i : {z | ENNReal.ofReal (p z) ≠ 0} ∩ π ⁻¹' Kᶜ = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w u
      exact u.2 (h w (fun g => u.1 (by rw [g,ENNReal.ofReal_zero])))
    rw [i,measure_empty]
  rw [← e,Measure.map_map U.continuous.measurable d.measurable,Measure.map_apply
    (U.continuous.comp d).measurable k.measurableSet.compl,phaseDensity,withDensity_apply_eq_zero m] at a
  by_contra y
  have o : IsOpen ({z | ENNReal.ofReal (p z) ≠ 0} ∩ (U ∘ π) ⁻¹' Kᶜ) :=
    (isOpen_ne_fun (ENNReal.continuous_ofReal.comp c) continuous_const).inter
      (k.isOpen_compl.preimage (U.continuous.comp d))
  exact (o.measure_pos volume ⟨z,(ENNReal.ofReal_pos.mpr nz).ne',y⟩).ne' a

end
end CoulombR12.Markers
