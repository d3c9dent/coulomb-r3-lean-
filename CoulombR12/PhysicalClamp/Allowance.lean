import CoulombR12.PhysicalClamp.Phase
import CoulombR12.CyclePowers.Radius
import CoulombR12.ClampedField.Asymptotic

/-! The error threshold and velocity derivative bound are uniform in both dyadic bins and all measured times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalClamp
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
open JumpArc (slope slope_pos Center)
open CoreEstimate (Match Motion ActualPair inner mulK discrepancy coeff perturb)
open SignedFlight (impulseError)
open Prescribed (spent distance)
variable {n : ℕ} {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P}
    {F : FlowData a T} {B : VlasovBackground} {C₇ : ℝ}
    {f : Profile P e.left e.right} {cal : Calibration B}
attribute [local irreducible] Density.move Returns.Force.go
open RetainedForce
open CoulombR12.Tree (μ₁ ι₀)
open UnmarkedTable (fixedP)
open ClampedField (Scale ValidChange)
open CoreForce (orient Follows)
open Returns (Force)

theorem allowance (cal : Calibration B) (C₇ c ε : ℝ)
    (one : 1 ≤ C₇) (cp : 0 < c) (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℝ in atTop, ∀ Q G : ℝ, N^(-32*μ₁) ≤ 2*Q →
      G ≤ δ*fixedP N μ₁ →
      inner cal C₇*(G+radius N Q) < slope cal.c C₇*Q/2 ∧
      constant B cal C₇ c*(G+radius N Q) ≤ ε*fixedP N μ₁ := by
  have sl := slope_pos cal.cp (zero_le_one.trans one)
  have ip := CoreEstimate.inner_pos cal one
  let k := constant B cal C₇ c
  have kp : 0 < k := by
    unfold k constant CoreForce.growth debit
    positivity [cal.pos2]
  let δ := min 1 (ε/(2*k))
  have dn : 0 < δ := by unfold δ;positivity
  have dk : δ*(2*k) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨δ,dn,?_⟩
  filter_upwards [CyclePowers.reach 1 1 zero_le_one zero_lt_one,
    CyclePowers.negligible (4*inner cal C₇) (slope cal.c C₇) (by positivity) sl,
    CyclePowers.reach k (ε/2) kp.le (by positivity),eventually_gt_atTop (0:ℝ)]
      with N r i h np Q G floor gx
  have pp : 0 < fixedP N μ₁ := by unfold fixedP Marks.raw;positivity
  have gb : G ≤ fixedP N μ₁ := gx.trans (mul_le_of_le_one_left pp.le (min_le_left ..))
  constructor
  · have rg : G+radius N Q ≤ 2*fixedP N μ₁ := by linarith only [gb,r Q floor]
    linarith only [i Q floor,mul_le_mul_of_nonneg_left rg ip.le]
  · change k*_ ≤ _
    linarith only [mul_le_mul_of_nonneg_right dk pp.le,
      mul_le_mul_of_nonneg_left gx kp.le,h Q floor]

lemma small (R : Scale) (rn : R.n = P.N) (v : Bin f C₇ R.c R.p R.q)
    (ang : pulseTheta P.N f.p f.Q ≤ P.N^(-2*ι₀)) :
    1/(R.n*R.p*R.q^2) ≤ 8*P.N^(-(2*ι₀)) := by
  rw [rn,←neg_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ang (by norm_num))
  unfold pulseTheta
  have x := P.hN
  have a := f.hQ
  have b := f.p_pos
  have t := v.pp
  have s := v.qp
  have h : f.p*f.Q^2 ≤ (2*R.p)*(2*R.q)^2 := by
    gcongr
    · exact v.pl
    · exact v.ql
  field_simp
  linarith only [h]

end
end CoulombR12.PhysicalClamp
