import CoulombR12.DatedPin.Small
import CoulombR12.DatedPin.Fast
import CoulombR12.DatedPin.Count

/-! Joint volume estimate at a separate anchor with the weighted velocity law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move
open CoulombR3.Section3.TreeVolume (Control)
variable {ν : Measure RoughPin} {A L Y H : ℝ} {U : Set (PhasePoint × RoughPin)}

theorem separate_volume (h : returnCondition W F.toDensity) (S₀ : Threshold W μ)
    (D : ℝ) (cl : 1 ≤ C) (ap : 0 ≤ A) (mp : 0 ≤ M)
    (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
      Buffered S₀ c n K → ∀ (J : Set PhasePoint) (p Q : ℝ), enlarged J (factor F C M*p) ⊆ K →
      (n:ℝ)^(-B) ≤ p → 0 < Q → ∀ {Y H L : ℝ} {ν : Measure RoughPin} [SFinite ν],
      Control A T Y H L ν → 0 < Y → ∀ U : Set (PhasePoint × RoughPin),
      (∀ x ∈ U, Separate F J p Q C M A x.1 x.2) →
      (volume.prod ν) U ≤ ENNReal.ofReal L * ENNReal.ofReal ((n:ℝ)^η * p^2) := by
  obtain ⟨R,rp,g⟩ := reference_range F.toDensity D
  have cp := zero_lt_one.trans_le cl
  filter_upwards [count h S₀ rp (half_pos (Initial.lag_pos F)) (half_pos he) hB hc,
    absorb_constant (expensive F C M) he,Subpower.const (cheap T A D C (limit F C M)) η he,
    eventually_gt_atTop 0] with n j b y np K m k i J p Q o l q Y H L ν iν e yp U f
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le l
  have ph := le_mul_of_one_le_left pp.le (factor_lo F cp mp)
  rcases le_or_gt Q (limit F C M*p) with s|s
  · have j' : enlarged J p ⊆ K := by
      rintro x ⟨z,hz,d⟩
      exact o ⟨z,hz,d.trans ph⟩
    apply (separate_slow cl q ap e yp s (j'.trans k) f).trans
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right y (sq_nonneg _))) _
  have z : factor F C M*p ≤ widen F (factor F C M*p) :=
    le_mul_of_one_le_left (pp.le.trans ph) (le_add_of_nonneg_right (by positivity [growth_pos F.toDensity]))
  have w : widen F (factor F C M*p) ≤ limit F C M*p := by
    unfold widen
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) pp.le
  have ql := le_mul_of_one_le_left q.le cl
  have w₁ : Q ≤ 2*growth F.toDensity*(C*Q) :=
    ql.trans (LaunchTest.speed_le (P:=F.toDensity) (Initial.ends F) (q.trans_le ql))
  obtain ⟨fin,cost⟩ := j K m i _ _ ((l.trans ph).trans z) ((w.trans s.le).trans w₁)
  have t := separate_fast (n:=n) (η:=η) cl q pp mp e yp s o
    (fun t ht x hx => g t ht x (mem_closedBall_zero_iff.mp (k hx))) f (MarkPins.outer fin cost)
  exact t.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right b
    (sq_nonneg _))) _)

end
end CoulombR12.DatedPin
