import CoulombR3.Section4.EnergyCompare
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


def errors (B : ExtendedBackground) (x : State n) (t : ℝ) :=
  |kin (run x t) - kinF B t| + |pot (run x t) - potF B t|

lemma errors_nn (B : ExtendedBackground) (x : State n) (t : ℝ) : 0 ≤ errors B x t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma kinetic_rate (h : Rates.Good G.extended C c ε x) (cp : 0 < C)
    (u : inside G.extended x) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T)
    (f : worst G.extended x ≤ (n:ℝ)^expo ε) :
    |kin (run x t) - kinF G.extended t| ≤ (C+G.extended.C0+1) * (n:ℝ)^expo ε := by
  have a : |fluct G.extended x t| ≤ (n:ℝ)^expo ε :=
    (at_le_sup (fluct_cont G x).abs ht).trans f
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (mean (refKin G.extended t) x) _).trans
    (add_le_add (mean_move h cp u np ht) a)

lemma bias (np : 1 ≤ (n:ℝ)) (ep : 0 < ε)
    (p : |pot x - (potF B 0 - potF B 0/n)| ≤ (n:ℝ)^expo ε) :
    |pot x - potF B 0| ≤ (1+potF B 0)*(n:ℝ)^expo ε := by
  have d := Real.rpow_le_rpow_of_exponent_le np (show (-1:ℝ) ≤ expo ε by unfold expo;linarith)
  rw [Real.rpow_neg (by positivity),Real.rpow_one] at d
  apply (abs_sub_le _ (potF B 0-potF B 0/n) _).trans
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg
    (div_nonneg (potF_nn _ _) (by positivity)),add_mul,one_mul,div_eq_mul_inv]
  exact add_le_add p (mul_le_mul_of_nonneg_left d (potF_nn ..))

lemma combined (h : Rates.Good G.extended C c ε x) (cp : 0 < C) (np : 1 ≤ (n:ℝ))
    (u : inside G.extended x) (ep : 0 < ε) (f : worst G.extended x ≤ (n:ℝ)^expo ε)
    (p : |pot x - (potF G.extended 0 - potF G.extended 0/n)| ≤ (n:ℝ)^expo ε)
    (ht : t ∈ Icc 0 T) :
    errors G.extended x t ≤ (3*(C+G.extended.C0+1)+(1+potF G.extended 0))*(n:ℝ)^expo ε := by
  have np' := zero_lt_one.trans_le np
  have k := kinetic_rate h cp u np' ht f
  have k₀ := kinetic_rate h cp u np' G.origin f
  rw [(run_spec np' h.init).1] at k₀
  have a := conserved np' h.init ht.1
  unfold total at a
  have q := bias (B:=G.extended) np ep p
  have w := conservation G ht
  unfold errors
  have z : |pot (run x t) - potF G.extended t| ≤
      2*((C+G.extended.C0+1)*(n:ℝ)^expo ε)+(1+potF G.extended 0)*(n:ℝ)^expo ε := by
    rw [abs_le] at k k₀ q ⊢
    constructor <;> linarith
  linarith

lemma absorb_power (C : ℝ) (h : b < d) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^b ≤ (n:ℝ)^d := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℕ)] with n e np
  have r : 0 < (n:ℝ) := by exact_mod_cast np
  exact (mul_le_mul_of_nonneg_right (show C ≤ (n:ℝ)^(d-b) from e)
    (Real.rpow_nonneg r.le b)).trans_eq (by rw [←Real.rpow_add r,sub_add_cancel])

/-- (energyrate), simultaneously at all times. -/
theorem energy_rate (G : Background.Solution a T) (h : High G.extended
    (fun _ => Rates.Good G.extended C c ε)) (cp : 0 < C) (ep : 0 < ε) :
    High G.extended (fun n x => ∀ t ∈ Icc 0 T, errors G.extended x t ≤
      (n:ℝ)^(-(1/2:ℝ)+ε)) := by
  have e : 0 < 1+2*expo ε := by unfold expo; linarith
  have g := absorb_power (3*(C+G.extended.C0+1)+(1+potF G.extended 0))
    (show expo ε < -(1/2:ℝ)+ε by unfold expo;linarith)
  apply ((h.both (inside_high _)).both ((worst_high G e).both (pot_high _ e))).mono
  filter_upwards [g,eventually_ge_atTop (1:ℕ)] with n b np x hx t ht
  exact (combined hx.1.1 cp (by exact_mod_cast np) hx.1.2 ep hx.2.1 hx.2.2 ht).trans b

end
end CoulombR3.Section4.Energy
