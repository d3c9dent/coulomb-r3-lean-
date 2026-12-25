import CoulombR3.Section4.MarginalPerturb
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


lemma amgm (hp : 0 ≤ p) (ep : 0 < η) (u : ℝ) :
    (Real.sqrt p + u)^2 ≤ (p+η)*(1+u^2/η) := by
  rw [add_sq,Real.sq_sqrt hp]
  have b := sq_nonneg (η-Real.sqrt p*u)
  rw [sub_sq,mul_pow,Real.sq_sqrt hp] at b
  field_simp
  linarith

lemma exp_pad (B : ExtendedBackground) (ht : t ∈ Icc 0 B.T)
    (ep : 0 < η) (b : ‖z‖ ≤ R) (u : ℝ) :
    (B.f t z+η)*(1+u^2/η) ≤
    Real.exp (η*size R + u^2/η) * regular B t R η z := by
  have f := regular_nn ht R ep.le z
  have a : normalizer R η ≤ Real.exp (η*size R) := by
    unfold normalizer
    rw [add_comm]
    exact Real.add_one_le_exp _
  have b₁ : 1+u^2/η ≤ Real.exp (u^2/η) := by rw [add_comm]; exact Real.add_one_le_exp _
  have r : normalizer R η * regular B t R η z = B.f t z + η := by
    rw [regular,pad_in b,mul_div_cancel₀ _ (normalizer_pos R ep.le).ne']
  rw [Real.exp_add,←r,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul a b₁ (by positivity) (Real.exp_pos _).le) f

lemma ratio (P : Background.ClassicalDensity T) (ht : t ∈ Icc 0 T)
    (ht' : t ∈ Icc 0 B.T) (f : P.f t = B.f t) (ep : 0 < η) (b : ‖z‖ ≤ R)
    (h : ‖w-z‖ ≤ d) :
    B.f t w ≤ Real.exp (η*size R + (slopeBound P^2/η)*d^2) * regular B t R η z := by
  have s := slope_pos P
  have a := root_square P ht z w
  rw [f] at a
  apply a.trans
  apply (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h s.le)) 2).trans
  apply (amgm (B.hf_nonneg _ ht' z) ep (slopeBound P*d)).trans
  rw [show slopeBound P^2/η*d^2 = (slopeBound P*d)^2/η by ring]
  exact exp_pad B ht' ep b _

def scale (n : ℕ) (ε : ℝ) := (n:ℝ)^Energy.expo ε

lemma scale_pos (np : 0 < (n:ℝ)) (ε : ℝ) : 0 < scale n ε := Real.rpow_pos_of_pos np _

lemma scale_sq (np : 0 < (n:ℝ)) (ε : ℝ) : scale n ε ^ 2 = (n:ℝ)^(-1+ε) := by
  rw [scale,←Real.rpow_mul_natCast np.le]
  congr 1
  unfold Energy.expo
  push_cast
  ring

lemma many_scale (np : 1 ≤ (n:ℝ)) (ep : 0 < ε) : 1 ≤ n*scale n ε := by
  have p := zero_lt_one.trans_le np
  unfold scale
  rw [←Real.rpow_one (n:ℝ)]
  conv_rhs => rhs; rw [Real.rpow_one]
  rw [←Real.rpow_add p]
  exact Real.one_le_rpow np (by unfold expo;linarith)

end
end CoulombR3.Section4.Marginal
