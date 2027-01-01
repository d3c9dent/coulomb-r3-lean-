import CoulombR12.Endpoint.Layers

/-! Unit weights at the closed directional endpoint by dyadic summation of both time orders. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

open Returns
variable {B : ℝ} {o : Observation}

lemma branch (P : Density T) (R d p r : ℝ) :
    (tests T R d).real (band P 0 r p) ≤ (tests T R d).real (band P 0 (r/2) p) +
      (tests T R d).real (band P (r/2) r p) := by
  apply le_trans _ (measureReal_union_le ..)
  refine measureReal_mono ?_
  rintro y ⟨a,⟨b,c⟩,u⟩
  rcases le_total (gap T y.1) (r/2) with h|h
  · exact Or.inl ⟨a,⟨b,h⟩,u⟩
  exact Or.inr ⟨a,⟨h,c⟩,u⟩

lemma ends (P : Density T) (R d p : ℝ) :
    (tests T R d).real (hit P p) ≤ (tests T R d).real (band P 0 (1+T) p) := by
  have a : ∀ᵐ y ∂tests T R d, y.1.1.1 ∈ Icc 0 T ∧ y.1.2 ∈ Icc 0 T ∧ d ≤ |y.1.2-y.1.1.1| :=
    Measure.quasiMeasurePreserving_fst.ae (ae_away T R d)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [a] with y hy h
  obtain ⟨⟨e,f⟩,⟨u,v⟩,_⟩ := hy
  refine ⟨h,⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith,by linarith⟩),?_⟩,trivial⟩
  unfold gap
  linarith [abs_nonneg (y.1.2-y.1.1.1)]

theorem average (q : Nonnegative P T) (ht : 0 ≤ T) (hr : 0 < R) (hd : 0 < d) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (hit P p) ≤ C * Secants.cost p := by
  obtain ⟨C,c,k⟩ := sliced q ht R hd
  let V := (velocities R).real univ
  let B := 2*V^2*(1+T)^2*C*R^2
  let D := 8*V^2*coeff P R d C
  have b : 0 ≤ B := by unfold B;positivity
  have e : 0 ≤ D := by have := coeff_nn P R d c;unfold D;positivity
  refine ⟨B+2*D,by positivity,?_⟩
  intro p hp
  let Z (r : ℝ) := (tests T R d).real (band P 0 (r*(1+T)) p)
  apply (ends P R d p).trans
  rw [show 1+T = 1*(1+T) by ring]
  apply Secants.dyadic (Z:=Z) hp one_pos le_rfl b e
  · intro r j u
    have m := volume_band (show 0 ≤ r*(1+T) by positivity) (by positivity) (core k hr hp)
    apply m.trans
    unfold B V
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ j.le u 2)
      (show 0 ≤ 2*(velocities R).real univ ^ 2*(1+T)^2*(C*R^2*p) by positivity)]
  intro r j _
  have m := (branch P R d p (r*(1+T))).trans (add_le_add le_rfl
    (layer_cost k c q hr hd hp (by positivity)))
  rwa [show r*(1+T)/2 = r/2*(1+T) by ring] at m

/-- Full statement of the directional implication, including c_T = 0. -/
theorem unit (P : Density T) (ht : 0 ≤ T) (q : 0 ≤ constant P T) :
    Hypotheses unitWeights P := by
  have := P.prob
  refine ⟨unit_mass _,unit_elastic _,?_⟩
  intro R d η hr hd he
  obtain ⟨C,c,h⟩ := average ((Directional.nonnegative_iff P ht le_rfl).mp q) ht hr hd
  refine ⟨1,C*(1+η⁻¹),le_rfl,by positivity,?_⟩
  intro p hp hu
  rw [unit_weighted,mul_assoc]
  exact (h p hp).trans (mul_le_mul_of_nonneg_left (Secants.absorb hp hu.le he) c)

end
end CoulombR12.Endpoint
