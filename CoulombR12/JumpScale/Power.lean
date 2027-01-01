import CoulombR12.CoreEstimate.Journey

/-! Large primary height makes the natural radius much smaller than the speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpScale
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

lemma lower (np : 0 < N) (qp : 0 < Q) (hp : N^(4*τ) ≤ effective N Q) :
    radius N Q * N^(2*τ) ≤ Q := by
  rw [radius_res np qp,div_mul_eq_mul_div,mul_comm Q]
  have d : 0 < effective N Q := by unfold effective;positivity
  rw [div_le_iff₀ (Real.sqrt_pos.mpr d),mul_comm Q]
  apply mul_le_mul_of_nonneg_right _ qp.le
  apply Real.le_sqrt_of_sq_le
  rw [←Real.rpow_mul_natCast np.le,show (2*τ)*(↑(2:ℕ):ℝ) = 4*τ by push_cast;ring]
  exact hp

lemma scaled (nn : 1 ≤ N) (qp : 0 < q) (scale : Q ∈ Icc q (2*q)) :
    radius N Q ≤ radius N q ∧ radius N q ≤ 2*radius N Q := by
  have np := zero_lt_one.trans_le nn
  have p := qp.trans_le scale.1
  constructor
  · unfold Passages.radius
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt scale.1)
  apply le_of_sq_le_sq _ (by positivity [Marks.radius_pos np p])
  rw [radius_sq np qp,mul_pow,radius_sq np p]
  field_simp
  linarith only [scale.2,qp]

lemma width (nn : 1 ≤ N) (qp : 0 < q) (scale : Q ∈ Icc q (2*q)) :
    radius N Q ≤ Q * (radius N q/q) ∧ Q * (radius N q/q) ≤ 4*radius N Q := by
  have np := zero_lt_one.trans_le nn
  have p := Marks.radius_pos np qp
  have r := scaled nn qp scale
  constructor
  · refine r.1.trans ?_
    rw [←mul_div_assoc,le_div_iff₀ qp,mul_comm _ q]
    exact mul_le_mul_of_nonneg_right scale.1 p.le
  calc
    _ ≤ (2*q)*(radius N q/q) := by gcongr;exact scale.2
    _ = 2*radius N q := by field_simp
    _ ≤ _ := by linarith [r.2]

lemma ratio (m : Match cal f) (nn : 1 ≤ P.N) (level : P.N^ξ ≤ f.Dscale)
    (l : 5*τ ≤ ξ) (tiny : cal.theta^2 ≤ P.N^τ) :
    radius P.N f.Q * P.N^(2*τ) ≤ f.Q := by
  have np := P.hN
  have p : 0 < effective P.N f.Q := by unfold effective;positivity [f.hQ]
  apply lower np f.hQ
  apply le_of_mul_le_mul_left _ (show 0 < P.N^τ by positivity)
  rw [←Real.rpow_add np]
  exact ((Real.rpow_le_rpow_of_exponent_le nn (by linarith : τ+4*τ ≤ ξ)).trans level).trans
    ((f.deflection m.deflect).trans (mul_le_mul_of_nonneg_right tiny p.le))

end
end CoulombR12.JumpScale
