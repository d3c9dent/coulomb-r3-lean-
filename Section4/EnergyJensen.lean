import CoulombR3.Section4.EnergyRate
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

open ProbabilityTheory TreeVolume
variable [NeZero n]

def edgeMoment (p : ℝ) (x : State n) :=
  (∑ e : Edge n, link e x ^ p) / (n:ℝ)^2

lemma edge_mean (B : ExtendedBackground) (p1 : 1 ≤ p) (p3 : p < 3) (n : ℕ) [NeZero n] :
    Integrable (edgeMoment p) (samples B (Fin n)) ∧
    (∫ x, edgeMoment p x ∂samples B (Fin n)) ≤ momentCap B p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have b (e : Edge n) := link_moment B e (zero_lt_one.trans_le p1) p3
  have i (e : Edge n) (_ : e ∈ Finset.univ) := (b e).1
  refine ⟨(integrable_finsetSum _ i).div_const _,?_⟩
  unfold edgeMoment
  rw [integral_div,integral_finsetSum _ i,div_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (fun e _ => (b e).2)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Edge,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma jensen (p1 : 1 ≤ p) (x : State n) : (2*pot x)^p ≤ edgeMoment p x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have e : 2*pot x = ((n:ℝ)^2)⁻¹ * (∑ i : Edge n, link i x) := by
    simp only [pot_scaled,Finset.sum_apply]
    ring
  have mass : (∑ _ : Edge n, ((n:ℝ)^2)⁻¹) = 1 := by
    simp only [Finset.sum_const,Finset.card_univ,Edge,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  have b := (convexOn_rpow p1).map_sum_le (w:=fun _ : Edge n => ((n:ℝ)^2)⁻¹)
    (p:=fun i => link i x) (fun _ _ => by positivity) mass (fun i _ => link_nn i x)
  simp only [smul_eq_mul,←Finset.mul_sum] at b
  rw [e,edgeMoment,div_eq_inv_mul]
  exact b

lemma kin_cap (h : inside B x) : kin x ≤ (1/2:ℝ)*B.C0^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold kin mean
  rw [div_le_iff₀ np]
  apply (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (ke_bound (h.base i))).trans_eq
  simp [mul_comm]

lemma initial_major (p1 : 1 ≤ p) (h : inside B x) :
    initial x ^ p ≤ (1/2:ℝ)*((2+B.C0^2)^p + edgeMoment p x) := by
  have l : initial x ≤ (1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x) := by
    unfold initial total
    linarith [kin_cap h]
  have b : ((1/2:ℝ)*(2+B.C0^2)+(1/2:ℝ)*(2*pot x))^p ≤
      1/2*(2+B.C0^2)^p+1/2*(2*pot x)^p :=
    (convexOn_rpow p1).2 (show 2+B.C0^2 ∈ Ici (0:ℝ) by rw [mem_Ici]; positivity)
      (show 2*pot x ∈ Ici (0:ℝ) from mul_nonneg (by norm_num) (pot_nn x))
      (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  apply (Real.rpow_le_rpow (zero_le_one.trans (initial_one x)) l
    (zero_le_one.trans p1)).trans
  apply b.trans
  linarith [jensen p1 x]

end
end CoulombR3.Section4.Energy
