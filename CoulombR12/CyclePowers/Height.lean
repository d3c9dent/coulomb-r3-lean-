import CoulombR12.CyclePowers.Radius
import CoulombR12.CrudeMark.Spike
import CoulombR12.CoreEstimate.Setup
import CoulombR12.Marks.Unmarked

/-! Physical mass and the large-speed bin imply a uniform power lower bound for the primary height. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePowers
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR12.Tree (μ₀ μ₁ ι₀)
variable {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground}
    {cal : Calibration B} {N M C K Q q x y b μ δ ι : ℝ}

open CoreEstimate (Match)
open CoulombR3.Section2.Background
variable {a T : ℝ} {F : FlowData a T} {f : Profile P e.left e.right}

lemma applied (h : Match cal f) : cal.Applies e :=
  ⟨f,h.speed,h.lower,h.upper,h.ratio,h.endtime,h.cell,h.deflect,h.width⟩

lemma exponent_ratio : 0 < μ₀ ∧ μ₁ = μ₀/10^6 := by
  norm_num [μ₁,μ₀,Tree.d₀,Fan.η]

/-- The weak large-speed edge has a primary height greater than one at all
sufficiently large sample sizes.  Here Q denotes the actual initial scale. -/
theorem height (cal : Calibration F.base) (A : Graph.Settings) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P}
      {f : Profile P e.left e.right}, P.N = N → Match cal f →
      N^μ₀ ≤ Dates.mass F.base A e → N^(-32*μ₁) ≤ 2*f.Q → N^(μ₀/2) ≤ f.Dscale := by
  have pos := exponent_ratio.1
  have gr : μ₀/4+μ₀/2 < μ₀ + -32*μ₁ := by rw [exponent_ratio.2];linarith
  filter_upwards [CrudeMark.major cal A (show 0 < μ₀/4 by positivity),
    Route.constants 2 (by norm_num) gr,eventually_ge_atTop (3:ℝ)]
    with N h c n₃ n P e f hn m lo floor
  subst N
  have x := P.hN
  have w : Dates.mass F.base A e ≤ Dates.cost cal A * Real.log P.N * f.Wscale := by
    rw [Profile.Wscale,m.speed]
    exact Dates.mass_upper A n₃ (applied m)
  have b := lo.trans (w.trans (mul_le_mul_of_nonneg_right h f.Wscale_pos.le))
  have g := mul_le_mul b floor (by positivity) (by positivity [f.Wscale_pos])
  apply le_of_mul_le_mul_left _ (show 0 < 2*P.N^(μ₀/4) by positivity)
  rw [Real.rpow_add x,Real.rpow_add x] at c
  rw [f.Dscale_eq]
  linarith only [c,g]

lemma angle_of (h : Match cal f) (z : angle e ≤ P.N^(-2*ι₀)) :
    pulseTheta P.N f.p f.Q ≤ P.N^(-2*ι₀) := by rw [h.speed]; exact z

lemma secondary_bound (m : Match cal f) (A : Graph.Settings)
    (n₁ : 1 ≤ P.N) (ψ : A.ψ/1000 ≤ μ₀/2)
    (un : Marks.Off e B.T A.Tbar A.A A.ψ (cell B.T B.L0))
    (d : P.N^(μ₀/2) ≤ f.Dscale) : f.ss ≤ 1 := by
  have eq : primary e = f.Dscale := by rw [f.peak_eq,m.speed];rfl
  have s : secondary e (cell B.T B.L0) = f.ss := by
    rw [Profile.ss,m.speed,m.cell];rfl
  have c := un.second
  rw [eq,s] at c
  apply le_of_mul_le_mul_left _ (show 0 < f.Dscale from
    (Real.rpow_pos_of_pos P.hN _).trans_le d)
  rw [mul_one]
  exact c.trans ((Real.rpow_le_rpow_of_exponent_le n₁ ψ).trans d)

lemma external (C ε : ℝ) (cn : 0 ≤ C) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, C*Marks.raw N (2*μ₁) ≤ ε*UnmarkedTable.fixedP N μ₁ := by
  filter_upwards [Route.constants (C/ε) (by positivity)
    (show -(1/2:ℝ)+2*μ₁ < -(1/2)+24*μ₁ by linarith [positive])] with N h
  rw [div_mul_eq_mul_div,div_le_iff₀ ep] at h
  exact h.trans_eq (mul_comm ..)

end
end CoulombR12.CyclePowers
