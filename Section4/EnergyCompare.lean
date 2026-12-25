import CoulombR3.Section4.EnergySupport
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


lemma ke_diff (hz : ‖z.2‖ ≤ C) (hw : ‖w.2‖ ≤ R) (h : ‖z.2 - w.2‖ ≤ b) :
    |ke z - ke w| ≤ (C+R) * b := by
  have hp := (norm_nonneg _).trans h
  have h₁ := (abs_norm_sub_norm_le z.2 w.2).trans h
  unfold ke
  rw [←mul_sub, sq_sub_sq, abs_mul, abs_mul,abs_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply le_trans (mul_le_of_le_one_left (by positivity) (by norm_num))
  exact mul_le_mul (add_le_add hz hw) h₁ (abs_nonneg _)
      (add_nonneg ((norm_nonneg _).trans hz) ((norm_nonneg _).trans hw))

lemma comparison {f g e : Fin n → ℝ} (np : 0 < (n:ℝ)) (cp : 0 ≤ C) (bp : 0 ≤ b)
    (le : ∀ i, |f i-g i| ≤ C * e i) (bd : (∑ i, e i^2)/n ≤ b^2) :
    |(∑ i, f i)/n - (∑ i, g i)/n| ≤ C*b := by
  have v := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) e
  simp only [one_pow,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at v
  have s : (∑ i, e i) ≤ b * n := by
    apply le_of_sq_le_sq (v.trans _) (by positivity)
    apply (mul_le_mul_of_nonneg_left ((div_le_iff₀ np).mp bd) np.le).trans_eq
    ring
  rw [←sub_div,abs_div,abs_of_pos np,←Finset.sum_sub_distrib,div_le_iff₀ np]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum fun i _ => le i).trans
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left s cp

def expo (ε : ℝ) := (-1+ε)/2

lemma mean_move (h : Rates.Good G.extended C c ε x) (cp : 0 < C)
    (u : inside G.extended x) (np : 0 < (n:ℝ)) (ht : t ∈ Icc 0 T) :
    |kin (run x t) - mean (refKin G.extended t) x| ≤
      (C+G.extended.C0) * (n:ℝ)^(expo ε) := by
  let B := G.extended
  apply comparison (f:=fun i => ke (run x t i)) (g:=fun i => ke (B.Φ t (x i)))
    (e:=Rates.error B x) np (add_nonneg cp.le (zero_le_one.trans B.hC0)) (by positivity)
  · intro i
    apply ke_diff ((norm_snd_le _).trans (h.phase t ht i))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (u.flow ht i))
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (label_le h i ht)
  rw [←Real.rpow_mul_natCast np.le,show expo ε * (↑(2:ℕ):ℝ) = -1+ε by
    unfold expo; push_cast;ring]
  exact h.strong

end
end CoulombR3.Section4.Energy
