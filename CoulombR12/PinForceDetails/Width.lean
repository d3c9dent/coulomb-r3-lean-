import CoulombR12.PinForceDetails.Central

/-! Exact reciprocal square-root width. Both core widths and the relative interaction radius shrink uniformly on the whole unmarked high range. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinForceDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Graph
open Passages.Individual (Isolated)
open CoulombR3.Section2.Background
open RetainedForce (keep safe force)
open Asymptotics
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n l : ℕ} {a T t p q c Q M G D C N d H K₀ δ ε s : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {cal : Calibration B} {A : Graph.Settings} {Λ : Finset ℝ} {e : LocalEdge P}
    {f : Profile P e.left e.right} {K : KeplerSolution}

lemma pair (A : Graph.Settings) (off : ¬Marks.marked B A.ψ e) :
    P.N^(30*A.ψ) < effective P.N e.initialScale := by
  have k := Marks.eligible off
  have z := pow_lt_pow_left₀ k (Real.rpow_nonneg P.hN.le _) (by decide : 3 ≠ 0)
  have g := mul_lt_mul_of_pos_left z P.hN
  unfold Marks.cutoff at g
  rw [←Real.rpow_mul_natCast P.hN.le] at g
  refine lt_of_eq_of_lt ?_ g
  rw [show 30*A.ψ = 1 + (-(1/3:ℝ)+10*A.ψ)*((3:ℕ):ℝ) by push_cast;ring,
    Real.rpow_add P.hN,Real.rpow_one]

theorem width (app : cal.Applies e) :
    duration e = (Real.sqrt (effective P.N e.initialScale * primary e))⁻¹ := by
  obtain ⟨f,q,_⟩ := app
  rw [←width_eq f q,show primary e = f.Dscale by rw [f.peak_eq,q];rfl,←q]
  exact f.relations.2.1

theorem uniform (B : VlasovBackground) (A : Graph.Settings) (cal : Calibration B)
    (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P},
      P.N = N → ¬ Marks.marked B A.ψ e → cal.Applies e → 1 ≤ primary e →
        duration e ≤ ε ∧ RetainedForce.width N e.initialScale ≤ ε ∧
        Passages.radius N e.initialScale ≤ ε^2*e.initialScale := by
  filter_upwards [RetainedForce.room (30*A.ψ) ε (by positivity [A.pp]) ep,
    eventually_ge_atTop (1:ℝ)] with N q o n P e sz off app large
  subst N
  have hi := (pair A off).le
  have bound := q _ hi
  have pos : 1 ≤ effective P.N e.initialScale :=
    (Real.one_le_rpow o (by positivity [A.pp])).trans hi
  have eq := width app
  obtain ⟨f,h,_⟩ := app
  have qp := f.hQ.trans_eq h
  refine ⟨?_,bound,?_⟩
  · rw [eq,Real.sqrt_eq_rpow,←Real.rpow_neg (by positivity)]
    have a := le_mul_of_one_le_right (zero_le_one.trans pos) large
    refine (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le pos) a (by norm_num)).trans ?_
    exact le_trans (Real.rpow_le_rpow_of_exponent_le pos (by norm_num : -(1/2:ℝ) ≤ -(1/4:ℝ))) bound
  rw [←RetainedForce.width_sq P.hN qp, mul_comm _ e.initialScale]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (RetainedForce.width_pos P.hN qp).le bound 2) qp.le

end
end CoulombR12.PinForceDetails
