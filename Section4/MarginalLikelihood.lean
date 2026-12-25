import CoulombR3.Section4.MarginalPrice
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


lemma half_pos_measure {H : Set X} (p : 1/2 ≤ μ.real H) : μ H ≠ 0 := by
  intro h
  rw [Measure.real,h,ENNReal.toReal_zero] at p
  norm_num at p

lemma half_charge {H : Set X} (p : 1/2 ≤ μ.real H) (b : 1 ≤ D) :
    (μ H)⁻¹ ≤ ENNReal.ofReal (Real.exp D) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.inv_ne_top.mpr (half_pos_measure p))
    (Real.exp_pos D).le,ENNReal.toReal_inv]
  apply le_trans _ (Real.add_one_le_exp _)
  have hp : 0 < μ.real H := by linarith
  change (μ.real H)⁻¹ ≤ _
  rw [←one_div,div_le_iff₀ hp]
  nlinarith

lemma event_density (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 1 ≤ (n:ℝ)) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n))
    (hy : y ∈ forward t (event G.extended C c ε n)) :
    density G.extended (event G.extended C c ε n) t y ≤
      ENNReal.ofReal (Real.exp (price P R*(n*scale n ε))) *
        productWeight (regular G.extended t R (scale n ε)) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  have p := zero_lt_one.trans_le np
  rw [density,weight_run G p ht,price,add_mul,one_mul,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  exact mul_le_mul' (half_charge b (many_scale np ep)) (event_weight G P ht f p hx u)

lemma compare_density {g w : X → ℝ≥0∞} {H : Set X} (μ : Measure X)
    (m : MeasurableSet H) (b : ∀ x ∈ H, g x ≤ ENNReal.ofReal C * w x) :
    (μ.restrict H).withDensity g ≤ ENNReal.ofReal C • μ.withDensity w := by
  rw [Measure.le_iff]
  intro A h
  rw [withDensity_apply _ h,Measure.restrict_restrict h,smul_apply,
    withDensity_apply _ h,smul_eq_mul,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (setLIntegral_mono' (h.inter m) fun x hx => b x hx.2).trans
    (lintegral_mono_set inter_subset_left)

theorem likelihood (G : Background.Solution a T) (P : Background.ClassicalDensity T)
    (ht : t ∈ Icc 0 T) (f : P.f t = G.extended.f t)
    (np : 1 ≤ (n:ℝ)) (ep : 0 < ε) (u : C ≤ R)
    (b : 1/2 ≤ (samples G.extended (Fin n)).real (event G.extended C c ε n)) :
    conditioned G.extended (event G.extended C c ε n) t ≤
      ENNReal.ofReal (Real.exp (price P R * (n*scale n ε))) •
        copies (referenceLaw G.extended t R (scale n ε)) n := by
  have h := zero_lt_one.trans_le np
  have m := event_m G.extended C c ε n
  rw [conditioned_density G h ht event_safe m, referenceLaw,product_density (regular_m ..)]
  exact compare_density _ (run_image h ht.1 event_safe m)
    (fun _ hy => event_density G P ht f np ep u b hy)

end
end CoulombR3.Section4.Marginal
