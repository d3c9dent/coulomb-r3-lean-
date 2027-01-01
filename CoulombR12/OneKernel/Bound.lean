import CoulombR12.OneKernel.Estimate
import CoulombR12.OneKernel.Impulse
import CoulombR12.Tree.Field

/-! An explicit signed-time version of encounter:oneW, with the time restriction inside the projected integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OneKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {a b c d x y r p q N C D E μ θ ε : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ}

open CoulombR12.Tree (μ₁)

def box (C p q : ℝ) (X Y : ℝ → PhasePoint) :=
  {t : ℝ | TwoFee.Test C p q (X t - Y t)}

def W (C p q : ℝ) (X Y : ℝ → PhasePoint) :=
  (box C p q X Y).indicator (fun _ => TwoFee.unit p q)

lemma box_meas (C p q : ℝ) (h : Continuous X) (k : Continuous Y) :
    MeasurableSet (box C p q X Y) :=
  (measurableSet_le (h.sub k).fst.norm.measurable measurable_const).inter
    (measurableSet_le (h.sub k).snd.norm.measurable measurable_const)

lemma read (C p q : ℝ) (h : Continuous X) (k : Continuous Y) (S : Set ℝ) :
    (∫⁻ t in S, W C p q X Y t) = mass (box C p q X Y ∩ S) p q := by
  have m := box_meas C p q h k
  rw [W,lintegral_indicator m,Measure.restrict_restrict m,mass]

/-- The speed restriction is only needed at points in the support of W.
    S can be the full projection of the admitting histories. -/
theorem oneW :
    ∀ᶠ n : ℕ in atTop, ∀ {a b C D E p q : ℝ} {X Y : ℝ → PhasePoint} {S : Set ℝ},
    a ≤ b → 0 ≤ C → Track a b D X → Track a b E Y → S ⊆ Icc a b →
    (n:ℝ)^(-32*μ₁) ≤ q → q ≤ 8 →
    (∀ t ∈ S, TwoFee.Test C p q (X t - Y t) →
      Admits n μ₁ p q t ((X t).2-(Y t).2)) →
    (∫⁻ t in S, W C p q X Y t) ≤ ENNReal.ofReal (budget a b C D E*(n:ℝ)^(1+200*μ₁)) := by
  have m : 130*μ₁ < 1 := by norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  have r : 0 ≤ μ₁ := by norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (estimate m),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop 1)] with n u nn
  intro a b C D E p q X Y S ab cn h k j s qu z
  rw [read C p q h.cont k.cont S]
  have bp : 0 ≤ budget a b C D E :=
    le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr ab)) (le_max_left ..)
  refine (u ab cn h k s qu ?_).trans (ENNReal.ofReal_le_ofReal (widen nn r bp))
  rintro t ⟨h₁,h₂⟩
  exact ⟨j h₂,h₁.1,z t h₂ h₁⟩

end
end CoulombR12.OneKernel
