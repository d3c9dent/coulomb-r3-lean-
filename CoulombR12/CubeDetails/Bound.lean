import CoulombR12.CubeDetails.Compare

/-! The two square sums at physical launch and observation times give the exponent 11/8 uniformly over all positive thresholds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CubeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Returns CoulombR12.Returns.Overlap
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {x y : R3} {T p R d c k a b r s t : ℝ} {W : Weights} {P : Density T}

/-- The first square can use exactly the tolerance √3 p. -/
theorem first (W : Weights) (P : Density T) (R d c : ℝ) (hp : 0 < p) :
    (∫ q, ∑' j, weight (goodFlights W P c) p R j q ^ 2 ∂away T R d) ≤
      (tests T R d).real (both W P c (Real.sqrt 3*p)) := by
  rw [←square_fubini]
  exact measureReal_mono (diagonal (goodFlights W P c) hp)

theorem second (P : Density T) (R d p : ℝ) :
    (∫ q, ∑' j, weight (allFlights P) p R j q ^ 2 ∂away T R d) ≤
      (tests T R d).real univ := by
  rw [←square_fubini]
  exact measureReal_mono (subset_univ _)

lemma radix (hp : 0 < p) (hc : 0 < c) (hb : 0 ≤ b) (k : ℝ) :
    Real.sqrt (b*(c⁻¹)^(2*k)*(Real.sqrt 3*p)^(3-1/4:ℝ)) =
      Real.sqrt (b*(Real.sqrt 3)^(11/4:ℝ)) * (c⁻¹)^k * p^(11/8:ℝ) := by
  have a : (c⁻¹)^(2*k) = ((c⁻¹)^k)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ c⁻¹)]
    push_cast
    rw [mul_comm k]
  have v : p^(11/4:ℝ) = (p^(11/8:ℝ))^2 := by
    rw [←Real.rpow_mul_natCast hp.le]
    norm_num
  rw [show (3-1/4:ℝ)=11/4 by norm_num,Real.mul_rpow (by positivity) hp.le,a,v]
  rw [show b * ((c⁻¹)^k)^2 * ((Real.sqrt 3)^(11/4:ℝ)*(p^(11/8:ℝ))^2) =
    (b*(Real.sqrt 3)^(11/4:ℝ))*((c⁻¹)^k*p^(11/8:ℝ))^2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- The integrated neighbour sum in the text, without using any
pointwise nonfocusing bound on the second velocity. -/
theorem estimate (h : returnCondition W P) (hR : 0 < R) (hd : 0 < d) :
    ∃ k C : ℝ, 1 ≤ k ∧ 0 ≤ C ∧ ∀ c p : ℝ, 0 < c → 0 < p → Real.sqrt 3*p < 1 →
      (∫ q, adjacent (goodFlights W P c) (allFlights P) R p q ∂away T R d) ≤
        C * (c⁻¹)^k * p^(11/8:ℝ) := by
  obtain ⟨k,C,hk,hC,b⟩ := pair_bound h hR hd (show 0 < (1/4:ℝ) by norm_num)
  let M := (tests T R d).real univ
  have hM : 0 ≤ M := measureReal_nonneg
  refine ⟨k,27 * Real.sqrt (C*(Real.sqrt 3)^(11/4:ℝ)) * Real.sqrt M,hk,by positivity,?_⟩
  intro c p hc hp hs
  have a := (first W P R d c hp).trans (b c _ hc (by positivity) hs)
  refine (cross (goodFlights W P c) (allFlights P) R (away T R d)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a) (by norm_num : (0:ℝ) ≤ 27))
    (Real.sqrt_le_sqrt (second P R d p)) (by positivity) (by positivity)).trans_eq ?_
  rw [radix hp hc hC k]
  dsimp only [M]
  ring

end
end CoulombR12.CubeDetails
