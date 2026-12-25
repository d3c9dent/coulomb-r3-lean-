import CoulombR3.Section4.QuadraticEmpirical
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}


def ke (z : PhasePoint) := (1/2:ℝ)*‖z.2‖^2
def pe (z w : PhasePoint) := ‖z.1-w.1‖⁻¹
def kin (x : State n) := mean ke x
def pot (x : State n) := (1/2:ℝ) * (∑ i, ∑ j, pe (x i) (x j)) / (n:ℝ)^2
def total (x : State n) := kin x + pot x
def initial (x : State n) := 1+total x

def law (B : ExtendedBackground) (t : ℝ) := phaseDensity (B.f t)
def twin (B : ExtendedBackground) (t : ℝ) := (law B t).prod (law B t)
def kinF (B : ExtendedBackground) (t : ℝ) := ∫ z, ke z ∂law B t
def potF (B : ExtendedBackground) (t : ℝ) := (1/2:ℝ)*(∫ q, pe q.1 q.2 ∂twin B t)

lemma kin_nn (x : State n) : 0 ≤ kin x := by
  unfold kin mean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by unfold ke;positivity) (by positivity)
lemma pot_nn (x : State n) : 0 ≤ pot x := by
  have e (i j : Fin n) : 0 ≤ pe (x i) (x j) := by unfold pe; positivity
  unfold pot
  exact div_nonneg (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => e i j)) (sq_nonneg _)
lemma initial_one (x : State n) : 1 ≤ initial x :=
  le_add_of_nonneg_right (add_nonneg (kin_nn x) (pot_nn x))

lemma kinetic_formula (x : State n) :
    kin x = (∑ i, ‖(x i).2‖^2)/(2*n) := by
  unfold kin mean ke
  rw [←Finset.mul_sum]
  ring

lemma potential_formula (x : State n) :
    pot x = (∑ p : Rates.Pair n, ‖diff x p.val.1 p.val.2‖⁻¹)/(n:ℝ)^2 := by
  have h (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, pe (x i) (x j)) = ∑ j, pe (x i) (x j) :=
    by
      apply Finset.sum_subset (Finset.erase_subset ..)
      intro j hj h
      have : j=i := by simpa using h
      simp [this,pe]
  have e := Rates.twice_pairs (fun i j => pe (x i) (x j))
    (fun i j => by unfold pe;rw [norm_sub_rev])
  simp_rw [h] at e
  rw [pot,e,←mul_assoc,one_div,inv_mul_cancel₀ (by norm_num),one_mul]
  rfl

lemma total_eq (x : State n) : total x = energy x / n := by
  unfold total energy kin mean pot ke pe diff
  ring

lemma conserved (np : 0 < (n:ℝ)) (hx : x ∈ safe 0) (ht : 0 ≤ t) :
    total (run x t) = total x := by
  rw [total_eq,total_eq,((run_spec np hx).2.2.2 t ht).2.1]

end
end CoulombR3.Section4.Energy
