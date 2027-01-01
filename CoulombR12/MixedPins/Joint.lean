import CoulombR12.MixedPins.Charges

/-! Charge the marked pins and enlarged weak pins in a single marginal. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I : Type} [DecidableEq I] {tag : I → Prop} {i j : I} {s S : Finset I}
    {ν : I → Measure RoughPin} {ρ : I → Measure R3}
    {a T R D K N ζ L C : ℝ} {t : I → ℝ} {p q : I → RoughPin}
    {w : I → (I → RoughPin) → ℝ≥0∞} {rank : I → ℕ}
    {f : (I → RoughPin) → ℝ≥0∞} {E : Set (I → RoughPin)} {z : ℝ≥0∞}
variable {fee : ℝ≥0∞}
open Inflate (estimate price)

omit [DecidableEq I] in
lemma charge (tag : I → Prop) (fee : ℝ≥0∞)
    (n₁ : 3 ≤ N) (dp : 0 ≤ D)
    (pay : Inflate.cost N D T a ζ K C ≤ 1/(L*blockCount N)) (i : I) :
    test tag fee (ENNReal.ofReal (estimate N ζ K C)) i *
      clock tag a T (D*Real.log N ^ 3) i univ ≤ test tag fee (price N L) i := by
  by_cases h : tag i
  · simp [test,clock,h]
  have np : 0 < N := by linarith
  have lp := log_pos_of_three_le n₁
  simp only [test,clock,h,↓reduceIte,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_neg_eq_add]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (Inflate.nonnegative np ζ K C)]
  apply ENNReal.ofReal_le_ofReal
  exact le_trans (le_of_eq (by unfold Inflate.cost; ring)) pay

theorem joint [∀ i, SigmaFinite (ν i)]
    (n₁ : 3 ≤ N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R) (tp : 0 ≤ T) (ap : 0 ≤ a)
    (dp : 0 ≤ D) (b : Charges E S rank tag w ν fee a T K N ζ C)
    (dom : ∀ i ∈ S, ¬tag i → ∃ m : Measure R3, IsProbabilityMeasure m ∧
      ν i ≤ ENNReal.ofReal (D*Real.log N^3) • FreePin.ref a T R m)
    (pay : Inflate.cost N D T a ζ K C ≤ 1/(L*blockCount N)) (m : Measurable f)
    (active : ∀ q, equal S p q → f q ≠ 0 → q ∈ E ∧ f q ≤ z * ∏ i ∈ S, w i q) :
    lmarginal ν S f p ≤ z * ∏ i ∈ S, test tag fee (price N L) i := by
  have a₀ (i) : ∃ m : Measure R3, IsProbabilityMeasure m ∧
      (i ∈ S → ¬tag i → ν i ≤ ENNReal.ofReal (D*Real.log N^3) • FreePin.ref a T R m) := by
    by_cases g : i ∈ S ∧ ¬tag i
    · obtain ⟨m,p,h⟩ := dom i g.1 g.2
      exact ⟨m,p,fun _ _ => h⟩
    exact ⟨Measure.dirac 0,inferInstance,fun x y => (g ⟨x,y⟩).elim⟩
  choose ρ prob d using a₀
  have _ : ∀ i, SigmaFinite (inside tag ν R ρ i) := inner_sigma rp tag
  have v := integrate m (put_meas tag S a T) (lift rp d) (fun _ => 0)
    (fun t _ => fixed_out tag a T t) active
    (simultaneous (ρ:=ρ) (by linarith) kp cp rp ((neg_nonpos.mpr ap).trans tp) b)
  exact v.trans (mul_le_mul_right (Finset.prod_le_prod fun i _ =>
    charge tag fee n₁ dp pay i) _)

end
end CoulombR12.MixedPins
