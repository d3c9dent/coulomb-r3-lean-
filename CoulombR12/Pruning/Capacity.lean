import CoulombR12.Pruning.Safe

/-! The common finite test budget pays for all lifted trees. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Scales.levels
lemma valid (r : Coordinates.Range) (hj : j < 2*r.g) : j < r.J := by
  unfold Coordinates.Range.J Pins.Powers.count
  omega

lemma upper (r : Coordinates.Range) (l j : ℕ) :
    Scales.hi r l j < 1 ∧ Scales.hi r l j ≤ r.p.nu := by
  constructor <;> linarith only [Scales.first_upper r l j,Scales.unit r,r.p.hnu_pos]

lemma capacity (hp : 0 < β) (hu : β < 1) (h : Sync.size g β ≤ k) :
    8 ≤ k ∧ ⌈2/β⌉₊+1 ≤ k := by
  have t : (1:ℝ) ≤ ((g:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) g]
  have z : 2/β + 8 ≤ 10^4*((g:ℝ)+1)^2/β := by
    apply (le_div_iff₀ hp).mpr
    rw [add_mul,div_mul_cancel₀ _ hp.ne']; linarith
  have r := z.trans (Nat.le_ceil _)
  have u : (8:ℝ) ≤ (Sync.size g β : ℝ) := le_trans (by linarith [show 0 < 2/β by positivity]) r
  have v : (⌈2/β⌉₊ : ℝ) + 1 ≤ (Sync.size g β : ℝ) :=
    le_trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/β by positivity)]) r
  constructor
  · exact le_trans (by exact_mod_cast u) h
  exact le_trans (by exact_mod_cast v) h

lemma fits (s : Tests r b k) (hl : l ≤ r.g) (hj : j < r.J) :
    8 ≤ k ∧ ⌈2/Scales.hi r l j⌉₊+1 ≤ k :=
  capacity (s.pos.trans_le (s.floor l hl j hj).2) (upper r l j).1 (s.size l hl j hj)

end
end CoulombR12.Pruning
