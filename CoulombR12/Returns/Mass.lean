import CoulombR12.Returns.Conditions
import CoulombR3.Section2.LocalAngular
import CoulombR3.Section4.MainObservables

/-! R12 (weights:sn). We take half the supremum of admissible radii.
The admissible sets shrink with n, and each contains n⁻ᵅ eventually
for every fixed α > 0. This avoids choosing a subsequence. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Returns
variable {μ : Measure PhasePoint} {W : Weights} {n m : ℕ} {A α : ℝ}

def low (W : Weights) (r : ℝ) := {z | W.θ z ≤ r}

theorem low_meas (W : Weights) (r : ℝ) : MeasurableSet (low W r) :=
  measurableSet_le W.θ_lip.continuous.measurable measurable_const

theorem moment_tail (h : massCondition W μ) (ha : 0 < A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → μ.real (low W r) ≤ M * r ^ A := by
  let f (z : PhasePoint) := (ENNReal.ofReal (W.θ z)) ^ (-A)
  have mf : Measurable f := W.θ_lip.continuous.measurable.ennreal_ofReal.pow measurable_const
  let M := ∫⁻ z, f z ∂μ
  have fin : M ≠ ⊤ := (h A ha).ne
  refine ⟨M.toReal,ENNReal.toReal_nonneg,?_⟩
  intro r hr
  have b : ENNReal.ofReal (r ^ A) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hr _)
  have i : μ (low W r) ≤ M * ENNReal.ofReal (r ^ A) := by
    have j := meas_ge_le_lintegral_div (μ:=μ) mf.aemeasurable
      (ε:=(ENNReal.ofReal (r ^ A))⁻¹) (by simp) (by simp [b])
    rw [ENNReal.div_eq_inv_mul,inv_inv,mul_comm] at j
    refine le_trans (measure_mono ?_) j
    intro z hz
    change _ ≤ ENNReal.ofReal (W.θ z) ^ (-A)
    rw [ENNReal.rpow_neg,ENNReal.inv_le_inv,← ENNReal.ofReal_rpow_of_nonneg hr.le ha.le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz) ha.le
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top fin ENNReal.ofReal_ne_top) i
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)] at a

def size (n : ℕ) : ℝ := max 1 (n:ℝ)
theorem size_pos (n : ℕ) : 0 < size n := zero_lt_one.trans_le (le_max_left ..)
theorem size_eq (hn : 0 < n) : size n = n :=
  max_eq_right (by exact_mod_cast hn)
theorem size_mono : Monotone size := fun _ _ h => max_le_max le_rfl (by exact_mod_cast h)

def radii (W : Weights) (μ : Measure PhasePoint) (n : ℕ) :=
  {r : ℝ | 0 < r ∧ r ≤ 1 ∧ Real.log (size n) * r ≤ 1 ∧
    μ.real (low W r) ≤ size n ^ (-20:ℝ)}

theorem radii_mono (W : Weights) (μ : Measure PhasePoint) (h : m ≤ n) :
    radii W μ n ⊆ radii W μ m := by
  rintro r ⟨p,b,c,g⟩
  have e := size_mono h
  exact ⟨p,b,(mul_le_mul_of_nonneg_right (Real.log_le_log (size_pos _) e) p.le).trans c,
    g.trans (Real.rpow_le_rpow_of_nonpos (size_pos _) e (by norm_num))⟩

theorem radii_bdd (W : Weights) (μ : Measure PhasePoint) (n : ℕ) :
    BddAbove (radii W μ n) := ⟨1,fun _ h => h.2.1⟩

theorem power_radius (h : massCondition W μ) (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-α) ∈ radii W μ n := by
  obtain ⟨M,_,b⟩ := moment_tail h (show 0 < (21:ℝ)/α by positivity)
  have l := tendsto_natCast_atTop_atTop.eventually
    (eventually_log_mul_rpow_small ha zero_le_one zero_lt_one)
  filter_upwards [l,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with n hn hp hm
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have p := zero_lt_one.trans_le a
  unfold radii
  rw [size_eq hp]
  refine ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos a (by linarith),?_,?_⟩
  · simpa only [one_mul] using hn
  refine (b _ (by positivity)).trans ?_
  rw [← Real.rpow_mul p.le,show -α*(21/α)=(-21:ℝ) by field_simp]
  have e : (n:ℝ)* (n:ℝ)^(-21:ℝ) = (n:ℝ)^(-20:ℝ) := by
    rw [mul_comm,← Real.rpow_add_one p.ne']
    norm_num
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (n:ℝ)^(-21:ℝ))).trans_eq e

theorem radii_nonempty (h : massCondition W μ) (n : ℕ) : (radii W μ n).Nonempty := by
  obtain ⟨m,a,b⟩ := ((power_radius h zero_lt_one).and (eventually_ge_atTop n)).exists
  exact ⟨_,radii_mono W μ b a⟩

/-- Inverse factors can be bounded by *any* given positive power. -/
def Subpower (u : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, u n ≤ (n:ℝ)^δ

structure Threshold (W : Weights) (μ : Measure PhasePoint) where
  s : ℕ → ℝ
  pos : ∀ n, 0 < s n
  bound : ∀ n, s n ≤ 1
  anti : Antitone s
  zero : Tendsto s atTop (𝓝 0)
  slow : Subpower fun n => (s n)⁻¹
  small : ∀ n : ℕ, 0 < n → μ.real (low W (s n)) ≤ (n:ℝ)^(-20:ℝ)

variable [IsFiniteMeasure μ]

def threshold (h : massCondition W μ) : Threshold W μ := by
  let s (n : ℕ) := sSup (radii W μ n) / 2
  have sp (n : ℕ) : 0 < s n := by
    obtain ⟨r,hr⟩ := radii_nonempty h n
    exact half_pos (hr.1.trans_le (le_csSup (radii_bdd ..) hr))
  have good (n : ℕ) : s n ∈ radii W μ n := by
    have u : s n < sSup (radii W μ n) := by have := sp n; unfold s at *; linarith
    obtain ⟨r,hr,v⟩ := exists_lt_of_lt_csSup (radii_nonempty h n) u
    have l := Real.log_nonneg (show 1 ≤ size n from le_max_left ..)
    exact ⟨sp n,v.le.trans hr.2.1,(mul_le_mul_of_nonneg_left v.le l).trans hr.2.2.1,
      (measureReal_mono (show low W (s n) ⊆ low W r from fun _ a => le_trans a v.le)).trans
        hr.2.2.2⟩
  refine ⟨s,sp,fun n => (good n).2.1,?_,?_,?_,fun n hn => by
    simpa only [size_eq hn] using (good n).2.2.2⟩
  · intro m n hmn
    exact div_le_div_of_nonneg_right
      (csSup_le_csSup (radii_bdd ..) (radii_nonempty h _) (radii_mono W μ hmn)) (by norm_num)
  · have g : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n => (sp n).le) ?_ g.inv_tendsto_atTop
    filter_upwards [g.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n l hn
    change s n ≤ (Real.log (n:ℝ))⁻¹
    rw [← one_div,le_div_iff₀ l,mul_comm]
    simpa only [size_eq hn] using (good n).2.2.1
  · intro δ hd
    have g := (tendsto_rpow_atTop (half_pos hd)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [power_radius h (half_pos hd),g.eventually (eventually_ge_atTop 2),
      eventually_gt_atTop 0] with n a b hp
    have p : 0 < (n:ℝ) := by exact_mod_cast hp
    change 2 ≤ (n:ℝ)^(δ/2) at b
    have e := le_csSup (radii_bdd ..) a
    rw [inv_le_iff_one_le_mul₀' (sp n)]
    change 1 ≤ sSup (radii W μ n) / 2 * (n:ℝ)^δ
    have t := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg p.le δ)
    rw [←Real.rpow_add p,show -(δ/2)+δ=δ/2 by ring] at t
    linarith

end Returns
end
end CoulombR12
