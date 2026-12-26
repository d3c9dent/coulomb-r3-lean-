import CoulombR3.Section4.EnergyPeakLimit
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


open TreeVolume
variable {u : ∀ n : ℕ, State n → Prop}

lemma finite_prefix {z : ℕ → Prop} (e : ∀ᶠ n : ℕ in atTop, z n) (dp : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n → z n ∨ 1 ≤ L*(n:ℝ)^(-d) := by
  obtain ⟨N,h⟩ := eventually_atTop.1 e
  refine ⟨1+(N:ℝ)^d,by positivity,?_⟩
  intro n np
  rcases le_total N n with hn|hn
  · exact Or.inl (h n hn)
  right
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  rw [Real.rpow_neg np'.le,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact (Real.rpow_le_rpow np'.le (by exact_mod_cast hn) dp.le).trans (le_add_of_nonneg_left zero_le_one)

lemma all_sizes (h : High B u) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ, 0 < n →
      1-C*(n:ℝ)^(-d) ≤ (samples B (Fin n)).real (High.domain B u n) := by
  obtain ⟨C,d,cp,dp,l⟩ := h.full
  obtain ⟨L,lp,a⟩ := finite_prefix l dp
  refine ⟨C+L,d,add_pos_of_nonneg_of_pos cp lp,dp,?_⟩
  intro n np
  have w : (samples B (Fin n)).real (High.domain B u n)ᶜ ≤ (C+L)*(n:ℝ)^(-d) := by
    rcases a n np with b|b
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right lp.le)
        (Real.rpow_nonneg (Nat.cast_nonneg n) (-d)))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq (ENNReal.toReal_ofReal (by positivity))
    exact measureReal_le_one.trans (b.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left cp) (by positivity)))
  rw [probReal_compl_eq_one_sub High.dom_meas] at w
  linarith

def Success (B : ExtendedBackground) (u : ∀ n : ℕ, State n → Prop) (C d : ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ E : Set (State n), MeasurableSet E ∧
    1-C*(n:ℝ)^(-d) ≤ (samples B (Fin n)).real E ∧ ∀ x ∈ E, u n x

lemma success (h : High B u) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ Success B u C d := by
  obtain ⟨C,d,cp,dp,l⟩ := all_sizes h
  exact ⟨C,d,cp,dp,fun n np =>
    ⟨High.domain B u n,High.dom_meas,l n np,fun _ v => High.valid v⟩⟩

end
end CoulombR3.Section4.Energy
