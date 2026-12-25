import CoulombR3.Section4.WarmQuarter
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Warm
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Background Picard MeanField InitialWindow Metric
open scoped RealInnerProductSpace InnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {I : Initial} {A D : Scales} {u₀ v₀ p₀ q₀ x₀ y₀ z₀ : R3} {i j' : Fin 3}
  {g : PhasePoint → ℝ} {h : R3 → ℝ} {U : R3 ≃ₗᵢ[ℝ] R3}


open Rotation

/-- Invariance under every simultaneous space and velocity rotation fixing
a given direction, with the spatial axis allowed to pass through any center. -/
def Axial (f : PhasePoint → ℝ) :=
  ∃ c u : R3, u ≠ 0 ∧ ∀ g : Rotation.SO, matrix g u = u → ∀ x v,
    f (c + matrix g (x-c),matrix g v) = f (x,v)

lemma invariant_center (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i)
    (U : R3 ≃ₗᵢ[ℝ] R3) (c : R3)
    (h : ∀ x v, (datum ha hd).p (c + U (x-c),U v) = (datum ha hd).p (x,v)) :
    U c = c := by
  have z := h 0 0
  rw [zero_sub,map_neg,← sub_eq_add_neg,map_zero] at z
  have q := spatial_level ha hd (by simp) z
  rw [q_zero] at q
  exact (sub_eq_zero.mp (q_eq ha q)).symm

lemma invariant_quad (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i)
    (U : R3 ≃ₗᵢ[ℝ] R3) (c : R3)
    (h : ∀ x v, (datum ha hd).p (c + U (x-c),U v) = (datum ha hd).p (x,v))
    (x : R3) : quad A (U x) = quad A x := by
  have ce := invariant_center ha hd U c h
  have q := q_nonneg A x
  let r := (Real.sqrt (quad A x + 1))⁻¹
  have rp : 0 < r := by unfold r; positivity
  have e : quad A (r • x) < 1 := by
    rw [q_smul,show r^2 = (quad A x+1)⁻¹ by
          rw [show r = _ from rfl,inv_pow,Real.sq_sqrt (by positivity)],inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have k := h (r • x) 0
  rw [map_zero,map_sub,ce,add_sub_cancel,map_smul] at k
  have p := spatial_level ha hd e k
  rw [q_smul,q_smul] at p
  exact mul_left_cancel₀ (pow_pos rp 2).ne' p

theorem no_axial (ha : ∀ i, 0 < A i) (hd : ∀ i, 0 < D i) (distinct : Injective A) :
    ¬ Axial (datum ha hd).p := by
  rintro ⟨c,u,_,h⟩
  obtain ⟨g,gu,p,ne⟩ := quarter_turn u
  let U : R3 ≃ₗᵢ[ℝ] R3 := Unitary.linearIsometryEquiv g.val
  have e := invariant_quad ha hd U c (h g gu)
  exact ne (involution ha distinct e p)

end
end CoulombR3.Section4.Warm
