import CoulombR12.IntervalTail.Combine
import CoulombR12.ExactScales.Interval

/-! The full twice-H window and the original neighbor charge, restricted only by the two physical endpoints. The factor 5 follows from the triangle inequality. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

def window (e : LocalEdge B) (p : LocalTestParams) :=
  {t : ℝ | |t - centre e| ≤ 2*span n p}

def charge (e f : LocalEdge B) (p : LocalTestParams) :=
  B.D_int f.left f.right (window e p ∩ Ioc 0 B.t₁)

lemma measurable (e : LocalEdge B) (p : LocalTestParams) : MeasurableSet (window e p) :=
  measurableSet_le (by fun_prop) measurable_const

lemma physical (h : B.t₀ = 0) (e f : LocalEdge B) (p : LocalTestParams) (Tbar : ℝ) :
    charge e f p = (f.dStar Tbar).real (window e p ∩ Ioi 0) :=
  (ExactScales.physical f Tbar h (measurable e p)).symm

include reg hit in
theorem total : 1 ≤ ∑ f ∈ e.neighbors, (n:ℝ)^(10*p.chi)*charge e f p := by
  have u := reg.setup.n₃
  rw [reg.size] at u
  have h : 3 ≤ n := by exact_mod_cast u
  exact ExactScales.intervalcharge (by omega) reg.setup.h0 hit

theorem far (loc : |s-centre e| ≤ span n p) (sep : 5*span n p < |t-s|)
    (hx : x ∈ window e p) : 2 * span n p < |t-x| := by
  change |x-centre e| ≤ 2*span n p at hx
  have z := (abs_sub_le t x s).trans (add_le_add le_rfl
    ((abs_sub_le x (centre e) s).trans (add_le_add hx ((abs_sub_comm _ _).trans_le loc))))
  linarith only [z,sep]

lemma span_pos (p : LocalTestParams) (np : 0 < N) : 0 < span N p :=
  Real.rpow_pos_of_pos np _

end
end CoulombR12.IntervalDetails
