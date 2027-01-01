import CoulombR12.CycleReturns.Radius
import CoulombR12.PairStage.Height
import CoulombR12.UnmarkedTable.Tolerance

/-! Speed floors and lossless visit bounds from the original return test and the physical graph weight of the isolated edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CycleReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}
open CoulombR12.Tree (μ₀)
variable {q μ γ : ℝ} {U : Returns.Force T}

variable {σ d η : ℝ} {F : FlowData a σ} {cal : Calibration F.base} {S : Graph.Settings}
    {Λ : Finset ℝ}

theorem lower (z : Dates.Ready cal S w.p Λ d M P) (logs : PairStage.Log cal S n γ)
    (iso : Individual.Isolated F.base e S.ε) (occ : Marks.noMark e σ S.Tbar S.A S.ψ ℓ P.t₁)
    (mass : Marks.weight e σ S.Tbar S.A ≤ P.N^μ) (sm : S.ψ/40+γ ≤ μ) :
    P.N^(-(2*μ)) ≤ e.initialScale := by
  have p := (PairStage.peak z.setup occ).trans (PairStage.conversion z logs iso)
  have i := p.trans (mul_le_mul_of_nonneg_left mass
    (mul_nonneg (Real.rpow_nonneg P.hN.le _) (z.setup.pos e).le))
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos P.hN (γ+μ))
  rw [←Real.rpow_add P.hN]
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith [z.setup.n₃] : 1 ≤ P.N)
    (show -(2*μ)+(γ+μ) ≤ -S.ψ/40 by linarith)).trans (i.trans_eq ?_)
  rw [Real.rpow_add P.hN]
  ring

theorem precise (z : Dates.Ready cal S w.p Λ d M P) (logs : PairStage.Log cal S n γ)
    (iso : Individual.Isolated F.base e S.ε) (height : P.N^b ≤ primary e)
    (mass : Marks.weight e σ S.Tbar S.A ≤ P.N^x) :
    e.initialScale⁻¹ ≤ P.N^γ * P.N^(x-b) := by
  have q := z.setup.pos e
  have l := height.trans (PairStage.conversion z logs iso)
  have i := l.trans (mul_le_mul_of_nonneg_left mass
    (mul_nonneg (Real.rpow_nonneg P.hN.le _) q.le))
  rw [inv_le_iff_one_le_mul₀ q]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos P.hN b)
  rw [one_mul]
  refine i.trans_eq ?_
  rw [Real.rpow_sub P.hN]
  have p := Real.rpow_pos_of_pos P.hN b
  field_simp

theorem light (nn : 1 ≤ N) (qp : 0 < Q) (q : Q⁻¹ ≤ N^γ * N^(x-a))
    (hi : x ≤ μ) (j0 : j-a+γ ≤ μ) :
    Marks.wide N (j/2) Q ≤ Marks.raw N μ := by
  have np := zero_lt_one.trans_le nn
  have u := UnmarkedTable.visit_px (j:=j) (v:=5*(μ-γ)) nn qp
    (Real.rpow_nonneg np.le γ) q (by linarith)
  refine u.trans ?_
  rw [UnmarkedTable.px,Real.sqrt_eq_rpow,←Real.rpow_mul np.le,Marks.raw,Marks.raw,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith)

end
end CoulombR12.CycleReturns
