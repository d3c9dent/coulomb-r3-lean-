import CoulombR3.Section4.EnergyPhase
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


lemma phase_assign [NeZero n] [IsProbabilityMeasure ρ] (x : State n) (v : confined ρ R) :
    assign x ρ ≤ 2*phaseMoment x + 4*R^2 := by
  let g (i : Fin n) := sq (x i) 0
  have h := selfPlan (uniform n) ρ
  have e := assign_finite x h v
  have i : Integrable (fun p => g p.1) ((uniform n).prod ρ) := by
    have m : MeasurePreserving Prod.fst ((uniform n).prod ρ) (uniform n) := ⟨measurable_fst,h.left⟩
    exact (m.integrable_comp (measurable_of_finite g).aestronglyMeasurable).mpr Integrable.of_finite
  apply (h.apply (f:=fun i => sq (x i)) (fun _ => sq_nn _) e).trans
  apply (integral_mono_ae e ((i.const_mul (2:ℝ)).add (integrable_const (4*R^2))) ?_).trans_eq
  · simp only [Pi.add_apply,integral_add (i.const_mul _) (integrable_const _),
      integral_const_mul,h.intLeft (measurable_of_finite g),uniform_integral,
      integral_const,probReal_univ,one_smul]
    rfl
  filter_upwards [h.lift_right (show ∀ᵐ z ∂ρ, ‖z‖ ≤ R from v)] with q hq
  have b := sq_ball (z:=(0:PhasePoint)) (show ‖(0:PhasePoint)‖ ≤ 0 by simp) hq
  change sq (x q.1) q.2 ≤ 2*sq (x q.1) 0 + 4*R^2
  linarith [sq_add (x q.1) 0 q.2]

def combinedError (B : ExtendedBackground) (x : State n) (t : ℝ) :=
  observed B x t ^ 2 + errors B x t

def peak (B : ExtendedBackground) (x : State n) := bulkSupOn (combinedError B x) B.T

def coeff (B : ExtendedBackground) := 13 + 8 * B.C0^2 + (kinF B 0 + potF B 0)

lemma coeff_pos (B : ExtendedBackground) : 0 < coeff B := by
  unfold coeff
  exact add_pos_of_pos_of_nonneg (by positivity) (add_nonneg (kinF_nn ..) (potF_nn ..))

lemma combined_nn (B : ExtendedBackground) (x : State n) (t : ℝ) :
    0 ≤ combinedError B x t := add_nonneg (sq_nonneg _) (errors_nn ..)

lemma error_cap (G : Background.Solution a T) (np : 0 < (n:ℝ)) (hx : x ∈ safe 0)
    (ht : t ∈ Icc 0 T) :
    errors G.extended x t ≤ initial x + (kinF G.extended 0 + potF G.extended 0) := by
  have a := abs_sub (kin (run x t)) (kinF G.extended t)
  have b := abs_sub (pot (run x t)) (potF G.extended t)
  rw [abs_of_nonneg (kin_nn _),abs_of_nonneg (kinF_nn ..)] at a
  rw [abs_of_nonneg (pot_nn _),abs_of_nonneg (potF_nn ..)] at b
  have e := conserved np hx ht.1
  unfold initial total errors at *
  linarith [conservation G ht]

theorem combined_cap [NeZero n] (G : Background.Solution a T) (np : 0 < (n:ℝ))
    (hx : x ∈ safe 0) (u : inside G.extended x) (ht : t ∈ Icc 0 T) :
    combinedError G.extended x t ≤ coeff G.extended * initial x := by
  let B := G.extended
  have := B.hf_prob t ht
  have w : observed B x t ^ 2 ≤ 2*phaseMoment (run x t)+4*B.C0^2 := by
    rw [observed,empirical_eq (inj_safe (safe_run np hx ht.1))]
    exact phase_assign _ (supports ht)
  have l := mul_le_mul_of_nonneg_left (initial_one x)
    (add_nonneg (show 0 ≤ 8*B.C0^2 by positivity) (add_nonneg (kinF_nn B 0) (potF_nn B 0)))
  unfold combinedError coeff
  linarith [phase_cap (B:=G.extended) np hx ht u.base,error_cap G np hx ht]

end
end CoulombR3.Section4.Energy
