import CoulombR12.FixedForce.Scales
import CoulombR12.CoreForce.Side

/-! Uniform accounting of the physical tail, the price of clipping and the residual phase error. -/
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

structure Funds (cal : Calibration B) (C₇ β τ N : ℝ) : Prop where
  large : 1 ≤ N
  slow : 4 ≤ N^τ
  price : Marks.constant B β + 1 ≤ N^τ
  error : 2 * inner cal C₇ ≤ N^τ
  tail : cal.K2 / slope cal.c C₇ ≤ N^τ
  force : bulkTraceConst B β ≤ N^τ
  stable : growth B ≤ N^τ

theorem funds (cal : Calibration B) (C₇ β : ℝ) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Funds cal C₇ β τ n := by
  apply tendsto_natCast_atTop_atTop.eventually
  have a := tendsto_rpow_atTop tp
  filter_upwards [eventually_ge_atTop (1:ℝ),a.eventually_ge_atTop 4,
    a.eventually_ge_atTop (Marks.constant B β + 1),a.eventually_ge_atTop (2 * inner cal C₇),
    a.eventually_ge_atTop (cal.K2 / slope cal.c C₇),a.eventually_ge_atTop (bulkTraceConst B β),
    a.eventually_ge_atTop (growth B)] with _ p h g i j k y
  exact ⟨p,h,g,i,j,k,y⟩

variable (b₁ : Funds cal C₇ β τ N)
include b₁

include xp tp low in
lemma amount_le :
    amount B β N (ξ+τ) Q ≤ raw N (ξ+2*τ) := by
  have a := b₁.large
  have np := zero_lt_one.trans_le a
  have h := (radius_le a low).trans (mono (D:=ξ/2) (G:=ξ+τ) a (by linarith))
  rw [amount,show ξ+2*τ = (ξ+τ)+τ by ring,plus np (ξ+τ) τ]
  refine (add_le_add le_rfl h).trans ?_
  rw [←add_one_mul]
  exact mul_le_mul_of_nonneg_right b₁.price (pos np _).le

lemma add (s : G ≤ raw N μ) (t : L ≤ raw N μ) :
    G+L ≤ raw N (μ+τ) := by
  have np := zero_lt_one.trans_le b₁.large
  rw [plus np]
  exact (add_le_add s t).trans ((by rw [two_mul] : raw N μ + raw N μ ≤ 2 * raw N μ).trans
    (mul_le_mul_of_nonneg_right (by linarith [b₁.slow]) (pos np _).le))

include xp tp low in
lemma bill_le (u : G ≤ raw N (ξ+2*τ)) (p : 0 ≤ G) :
    bill cal C₇ G N Q ≤ raw N (2*ξ+4*τ) := by
  have a := b₁.large
  have np := zero_lt_one.trans_le a
  rw [bill,←mul_assoc,show 2*ξ+4*τ = 2*ξ+3*τ+τ by ring]
  apply add b₁
  · apply (mul_le_mul b₁.error u p (Real.rpow_pos_of_pos np τ).le).trans
    rw [←plus np]
    exact mono a (by linarith)
  exact (tail_price a low b₁.tail).trans (mono a (by linarith))

include xp tp in
lemma impulse (h : 5*ξ ≤ δ) (p : L ≤ raw N (2*ξ+4*τ)) :
    bulkTraceConst B β * wide N ((δ+2*τ)/2+τ) 1 + L ≤ raw N (δ/2+5*τ) := by
  have a := b₁.large
  have np := zero_lt_one.trans_le a
  rw [one np,show δ/2+5*τ = δ/2+4*τ+τ by ring]
  apply add b₁
  · apply (mul_le_mul_of_nonneg_right b₁.force (pos np _).le).trans
    rw [←plus np];exact mono a (by linarith)
  exact p.trans (mono a (by linarith))

include xp tp in
lemma errors (h : G ≤ raw N (ξ+2*τ)) (p : L ≤ raw N (2*ξ+4*τ)) :
    2*G+(L+raw N 0) ≤ raw N (2*ξ+5*τ) := by
  have a := b₁.large
  have u := h.trans (mono (G:=2*ξ+4*τ) a (by linarith))
  have y := mono (D:=0) (G:=2*ξ+4*τ) a (by linarith)
  rw [show 2*ξ+5*τ = 2*ξ+4*τ+τ by ring,plus (zero_lt_one.trans_le a)]
  exact le_trans (by linarith only [u,y,p] :
    2*G+(L+raw N 0) ≤ 4 * raw N (2*ξ+4*τ))
    (mul_le_mul_of_nonneg_right b₁.slow (pos (zero_lt_one.trans_le a) _).le)

lemma phase (ξ : ℝ) :
    growth B * raw N (2*ξ+5*τ) ≤ raw N (2*ξ+6*τ) := by
  have np := zero_lt_one.trans_le b₁.large
  rw [show 2*ξ+6*τ = 2*ξ+5*τ+τ by ring,plus np (2*ξ+5*τ) τ]
  exact mul_le_mul_of_nonneg_right b₁.stable (pos np _).le

end
end CoulombR12.FixedForce
