import CoulombR3.Section4.UnitsTrajectory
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


def lower (b c : ℝ) := min ((b^2)⁻¹*c) (c / stretch b⁻¹)

lemma lower_pos (bp : 0 < b) (cp : 0 < c) : 0 < lower b c :=
  lt_min (mul_pos (by positivity) cp) (div_pos cp (stretch_pos (inv_pos.mpr bp)))

lemma good (v : F.Valid P) (h : Clock b T S) (x : State n)
    (p : F.Good ε c C x) (g : largeEnough b ε η n) (u : stretch b*C ≤ L) :
    (frame F h).Good η (lower b c) L (array b n x) := by
  have sp := stretch_pos h.pos
  refine ⟨array_safe h.pos p.init,(mse_up F h x).trans
    ((mul_le_mul_of_nonneg_left p.mean (sq_nonneg _)).trans g.1),?_,?_,?_,?_⟩
  · intro t ht i
    rw [runs h.pos _ ht.1,entry]
    exact (phase_norm h.pos _).trans ((mul_le_mul_of_nonneg_left
      (p.phase _ (h.mem ht) i) sp.le).trans u)
  · intro t ht i j ne
    rw [runs h.pos _ ht.1,dist_scale]
    refine (div_le_div_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p.apart _ (h.mem ht) i j ne) (by positivity)
  · intro t ht
    obtain ⟨a,d⟩ := p.wasserstein _ (h.mem ht)
    have r : 0 ≤ (n:ℝ)^(-(1/6:ℝ)) := by positivity
    constructor
    · refine (mul_le_mul_of_nonneg_right (min_le_right ..) r).trans ?_
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀' (stretch_pos (inv_pos.mpr h.pos))).mpr
        (a.trans (observed_down v h x ht))
    · refine (observed_up v h x ht).trans ((mul_le_mul_of_nonneg_left d sp.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right u r
  · intro t ht
    rw [errors_scale v h x ht]
    exact (mul_le_mul_of_nonneg_left (p.energy _ (h.mem ht)) (sq_nonneg _)).trans g.2

lemma tv_rate (v : F.Valid P) (h : Clock b T S) (p : F.TotalVariation ε C d)
    (cp : 0 ≤ C) (cl : C ≤ L) (el : ε ≤ η) :
    (frame F h).TotalVariation η L d := by
  intro n k kp kn t ht
  rw [distance_eq v h (by exact_mod_cast kp.trans_le kn) kn ht]
  exact tv_mono p cp cl le_rfl el kp kn _ (h.mem ht)

lemma pull_array (v : F.Valid P) (h : Clock b T S) (n : ℕ) :
    MeasurePreserving (array b⁻¹ n) ((frame F h).ensemble n) (F.ensemble n) := by
  have m := (array b⁻¹ n).continuous.measurable
  have a := array_law v h n
  refine ⟨m,?_⟩
  rw [← a.map_eq,Measure.map_map m a.measurable,
    show ⇑(array b⁻¹ n) ∘ array b n = id from funext (array_cancel h.pos),Measure.map_id]

end
end CoulombR3.Section4.Units
