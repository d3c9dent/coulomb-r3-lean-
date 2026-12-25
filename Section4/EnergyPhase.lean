import CoulombR3.Section4.EnergyTravel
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


def phaseMoment (x : State n) := mean (fun z => sq z 0) x

lemma phase_nn (x : State n) : 0 ≤ phaseMoment x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nn ..) (Nat.cast_nonneg _)

lemma kinetic_cap (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : 0 ≤ t) :
    kin (run x t) ≤ initial x := by
  have e := conserved np hx ht
  unfold initial
  rw [←e]
  unfold total
  linarith [pot_nn (run x t)]

lemma kinetic_integral (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (B : ExtendedBackground) :
    (∑ i, ∫ r in Icc 0 B.T, ke (run x r i))/n ≤ initial x := by
  have c : ContinuousOn (fun r => kin (run x r)) (Icc 0 B.T) :=
    (kin_c n).comp_continuousOn ((run_spec np hx).2.1.mono Icc_subset_Ici_self)
  have e : (∫ r in Icc 0 B.T, kin (run x r)) =
      (∑ i, ∫ r in Icc 0 B.T, ke (run x r i))/n := by
    have j (i : Fin n) (_ : i ∈ Finset.univ) :
        IntegrableOn (fun r => ke (run x r i)) (Icc 0 B.T) :=
      (continuousOn_const.mul ((motion_cont np hx B.T i).norm.pow 2)).integrableOn_Icc
    unfold kin mean
    rw [integral_div,integral_finsetSum _ j]
  rw [←e]
  exact (integral_mono_ae c.integrableOn_Icc (integrable_const (initial x))
    ((ae_restrict_mem measurableSet_Icc).mono fun _ h => kinetic_cap np hx h.1)).trans
      (int_const_le (interval_mass B) (zero_le_one.trans (initial_one x)))

theorem phase_cap (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : t ∈ Icc 0 B.T)
    (b : ∀ i, ‖x i‖ ≤ R) :
    phaseMoment (run x t) ≤ 2*R^2 + 6*initial x := by
  have w (i : Fin n) : sq (run x t i) 0 ≤ 2*R^2 +
      4*(∫ r in Icc 0 B.T, ke (run x r i)) + 2*ke (run x t i) := by
    have l := travel np hx ht i (b i)
    simp only [Quadratic.sq,Prod.fst_zero,Prod.snd_zero,sub_zero,ke] at l ⊢
    linarith
  unfold phaseMoment mean
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => w i) np.le).trans
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,add_div]
  rw [mul_div_cancel_left₀ _ np.ne',mul_div_assoc,mul_div_assoc]
  have k := kinetic_cap np hx ht.1
  unfold kin mean at k
  linarith [kinetic_integral np hx B]

end
end CoulombR3.Section4.Energy
