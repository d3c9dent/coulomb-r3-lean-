import CoulombR12.MarkDetails.Minimum

/-! Uniform divergence of the minimum distance relative to the bootstrap radius, also when the stopping time and the tagged edge vary. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

theorem separated (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M C : ℝ) (small : 100*A.ψ < 2*μ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {e : LocalEdge P},
      Dates.Ready cal A w.p Λ d M P → Marks.marked F.base A.ψ e →
      e.initialScale ≤ P.N^(-8*μ) →
      ∀ t ∈ Icc 0 P.t₁, C*P.N^(-(1/2:ℝ)+2*μ) ≤ P.r e.left e.right t := by
  have mp : 0 < μ := by linarith [A.pp]
  filter_upwards [PairStage.logs cal A (sub_pos.mpr small),
    ((tendsto_rpow_atTop mp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C]
      with n lg l P e z tag u t ht
  have nn : 1 < P.N := by linarith [z.setup.n₃]
  have p : 0 < logFee cal A P.N :=
    mul_pos (div_pos A.ap cal.lp) (Real.log_pos nn)
  have b : logFee cal A P.N * P.N^(100*A.ψ) ≤ P.N^(2*μ) := by
    have a : logFee cal A P.N ≤ P.N^(2*μ-100*A.ψ) := by rw [z.size]; exact lg
    refine (mul_le_mul_of_nonneg_right a (by positivity [P.hN])).trans ?_
    rw [←Real.rpow_add P.hN,sub_add_cancel]
  refine le_trans ?_ ((slow P.hN (z.setup.pos e) u b (by positivity [P.hN])).trans
    (minimum z tag ht))
  have k : C ≤ P.N^μ := by rw [z.size];exact l
  refine (mul_le_mul_of_nonneg_right k (by positivity [P.hN])).trans ?_
  rw [←Real.rpow_add P.hN]
  exact le_of_eq (by congr 1;ring)

end
end CoulombR12.MarkDetails
