import CoulombR12.CoreForce.Total
import CoulombR12.CoreForce.Field
import CoulombR12.PlainJump.Event

/-! Translate velocity lower bounds to uniform costs at the common force cutoff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FixedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)

open CoreForce (width width_pos growth bill tail)
open Marks (raw wide)
open Prescribed (Recipe)
open JumpScale (amount)
open JumpTest (center)
variable {β τ ξ ρ η χ μ : ℝ} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {d : ℝ} {cal₀ : Calibration F.base}
    {W₀ : Returns.Weights} {S : Returns.Threshold W₀ (Initial.law F.extended)}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable (nn : 1 ≤ N) (xp : 0 ≤ ξ) (tp : 0 < τ) (low : N^(-ξ) ≤ Q)

lemma one (np : 0 < N) (d : ℝ) : wide N d 1 = raw N d := by
  rw [wide,raw,Real.rpow_add np,Real.rpow_neg np.le,←Real.sqrt_eq_rpow,
    Passages.radius,Real.sqrt_one,div_one]

lemma pos (np : 0 < N) (d : ℝ) : 0 < raw N d :=
  Real.rpow_pos_of_pos np _

lemma plus (np : 0 < N) (d v : ℝ) : raw N (d+v) = N^v * raw N d := by
  rw [raw,raw,←Real.rpow_add np];ring_nf

include nn in
lemma mono (d : D ≤ G) : raw N D ≤ raw N G :=
  Real.rpow_le_rpow_of_exponent_le nn (by linarith)

include nn low in
lemma upper (v : ℝ) : wide N v Q ≤ raw N (v+ξ/2) := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le low
  apply le_of_sq_le_sq _ (pos np _).le
  rw [Initial.wide_sq np qp,raw,←Real.rpow_mul_natCast np.le,div_le_iff₀ qp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity))
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by push_cast;linarith)

include nn low in
lemma radius_le : radius N Q ≤ raw N (ξ/2) := by
  simpa only [wide,Real.rpow_zero,mul_one,zero_add] using upper nn low 0

include nn low in
lemma tight (v : ρ + 3*ξ/2 ≤ 1/2) : wide N ρ Q ≤ Q :=
  (upper nn low _).trans ((Real.rpow_le_rpow_of_exponent_le nn (by linarith)).trans low)

include nn low in
lemma tail_price (p : cal.K2 / slope cal.c C₇ ≤ N^τ)  :
    tail cal C₇ N Q ≤ raw N (2*ξ+τ) := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le low
  have v : width N = raw N 0 := by simpa [wide,CoreForce.width] using one np 0
  rw [tail,div_le_iff₀ (by positivity),v]
  have u := pos np 0
  refine (mul_le_mul_of_nonneg_right p u.le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.rpow_pos_of_pos np _).le low 2) (pos np _).le))
  rw [raw,raw,←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by push_cast;linarith)

end
end CoulombR12.FixedForce
