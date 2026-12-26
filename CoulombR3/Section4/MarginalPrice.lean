import CoulombR3.Section4.MarginalRatio
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}


def price (P : Background.ClassicalDensity T) (R : ℝ) :=
  1 + (size R + slopeBound P^2)

lemma price_pos (P : Background.ClassicalDensity T) (R : ℝ) : 0 < price P R :=
  add_pos_of_pos_of_nonneg one_pos (add_nonneg (size_nn R) (sq_nonneg _))

def cost (R L η e : ℝ) := η*size R + (L^2/η)*e^2

lemma cost_sum {e : Fin n → ℝ} (np : 0 < (n:ℝ)) (ep : 0 < η)
    (b : (∑ i, e i ^ 2) / n ≤ η^2) (R L : ℝ) :
    (∑ i, cost R L η (e i)) ≤ (size R + L^2) * (n*η) := by
  simp only [cost,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((div_le_iff₀ np).mp b)
    (show 0 ≤ L^2/η by positivity))).trans_eq
  field_simp

lemma tensor_ratio {f g : PhasePoint → ℝ} {d : Fin n → ℝ}
    (h : ∀ i, f (x i) ≤ Real.exp (d i) * g (y i)) (b : (∑ i, d i) ≤ K) :
    productWeight f x ≤ ENNReal.ofReal (Real.exp K) * productWeight g y := by
  have u := Finset.prod_le_prod (s:=Finset.univ) fun i _ => ENNReal.ofReal_le_ofReal (h i)
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le,Finset.prod_mul_distrib] at u
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (d i)).le),←Real.exp_sum] at u
  exact u.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr b)) _)

lemma event_weight (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 0 < (n:ℝ)) (h : x ∈ event G.extended C c ε n) (u : C ≤ R) :
    productWeight (G.extended.f 0) x ≤
      ENNReal.ofReal (Real.exp ((size R + slopeBound P^2)*(n*scale n ε))) *
      productWeight (regular G.extended t R (scale n ε)) (run x t) := by
  rw [←weight_run G np ht, recovered,reverse_run np ht.1]
  apply tensor_ratio (d:=fun i => cost R (slopeBound P) (scale n ε) (Rates.error G.extended x i))
  · intro i
    exact ratio P ht ht f (scale_pos np ε) ((event_phase np h ht i).trans u) (event_pair np h ht i)
  exact cost_sum np (scale_pos np ε) (by rw [scale_sq np];exact event_strong np h) _ _

end
end CoulombR3.Section4.Marginal
