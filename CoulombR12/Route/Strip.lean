import CoulombR12.Route.Prices

/-! The negative-time strip under the full signed pin reference. A product constraint on time and velocity suffices. No lower speed bound is required. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {a T D R s t u r δ η N L K c : ℝ} {e : RoughPin} {m n : Measure R3}
    [IsProbabilityMeasure m] [IsProbabilityMeasure n] {U : Set (RoughPin × RoughPin)}

def Permit (δ : ℝ) (e : RoughPin) := e.1 < 0 → |e.1| * ‖e.2.2‖ ≤ δ^2

def low (δ : ℝ) : Set RoughPin :=
  {e | e.1 ∈ Icc (-δ) 0} ∪ univ ×ˢ univ ×ˢ closedBall (0:R3) δ

lemma early (h : Permit δ e) (s : e.1 < 0) (dp : 0 < δ) : e ∈ low δ := by
  by_cases a : -δ ≤ e.1
  · exact Or.inl ⟨a,s.le⟩
  refine Or.inr ⟨trivial,trivial,mem_closedBall_zero_iff.mpr ?_⟩
  have j : δ ≤ |e.1| := by rw [abs_of_neg s]; linarith
  have g := (mul_le_mul_of_nonneg_right j (norm_nonneg _)).trans (h s)
  rw [sq] at g
  exact (mul_le_mul_iff_right₀ dp).mp g

def size (R : ℝ) := 257 * unitBallVolumeR3 * R^2
def mass (a T R : ℝ) := (T - -a)*size R
def toll (a T R : ℝ) := size R + (T - -a)*(257*unitBallVolumeR3)

lemma size_nn (R : ℝ) : 0 ≤ size R := by
  have := unitBallVolumeR3_nonneg
  unfold size
  positivity

lemma mass_nn (j : -a ≤ T) (R : ℝ) : 0 ≤ mass a T R :=
  mul_nonneg (sub_nonneg.mpr j) (size_nn R)

lemma toll_nn (j : -a ≤ T) (R : ℝ) : 0 ≤ toll a T R :=
  add_nonneg (size_nn R) (mul_nonneg (sub_nonneg.mpr j)
    (mul_nonneg (by norm_num) unitBallVolumeR3_nonneg))

theorem ref_cost (j : -a ≤ T) (h : 0 < R) (m : Measure R3) [IsProbabilityMeasure m] :
    FreePin.ref a T R m univ ≤ ENNReal.ofReal (mass a T R) := by
  have := Fork.velocity_finite h
  rw [FreePin.ref,←univ_prod_univ,Measure.prod_prod,←univ_prod_univ,Measure.prod_prod,
    Measure.restrict_apply_univ,Real.volume_Icc,measure_univ,one_mul,mass,
    ENNReal.ofReal_mul (sub_nonneg.mpr j)]
  exact mul_le_mul_right (roughPinVelocityLaw_total h) _

theorem early_cost (j : -a ≤ T) (h : 0 < R) (dp : 0 < δ) (du : δ ≤ 1)
    (m : Measure R3) [IsProbabilityMeasure m] :
    FreePin.ref a T R m (low δ) ≤ ENNReal.ofReal (toll a T R*δ) := by
  have := Fork.velocity_finite h
  have tn := sub_nonneg.mpr j
  have w := unitBallVolumeR3_nonneg
  have e : FreePin.ref a T R m ≤ (1:ℝ≥0∞) • (volume.prod (m.prod (roughPinVelocityLaw R))) := by
    rw [one_smul]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have b := roughPin_time_window (a:= -δ) (b:=0) h e
  rw [one_mul,zero_sub,neg_neg] at b
  refine (measure_union_le ..).trans ((add_le_add b ?_).trans
    (b:=ENNReal.ofReal δ * ENNReal.ofReal (size R) +
      ENNReal.ofReal (T - -a) * ENNReal.ofReal (257*unitBallVolumeR3*δ^2)) ?_)
  swap
  · rw [←ENNReal.ofReal_mul dp.le,←ENNReal.ofReal_mul tn,
      ←ENNReal.ofReal_add (mul_nonneg dp.le (size_nn R)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold toll
    nlinarith [mul_nonneg (mul_nonneg tn w) (show 0 ≤ δ-δ^2 by nlinarith)]
  rw [FreePin.ref,Measure.prod_prod,Measure.prod_prod,Measure.restrict_apply_univ,
    Real.volume_Icc,measure_univ,one_mul]
  exact mul_le_mul_right (roughPinVelocityLaw_ball R 0 dp) _


end
end CoulombR12.Route
