import CoulombR12.WindowPayment.Tree

/-! On either root convention, the integrated function dominates the physical charge or its reassigned-time density. No comparison with an artificial block time is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowPayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Reduction
open TreeVolume (Ed label)
open FirstEquality (power power_plus power_le)
open Seeds (Compatible internal graphOf)
open VelocityTest (name keptSet)
open Flight (adjusted)
open IntervalEvent (Hit Duo)
open IntervalTail (Costs span)
open IntervalDetails (charge)
open IntervalDecision (Heavy)
open CoulombR12.Tree (μ₁)
open CoulombR3.Section4.Marginal (Free)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {n k : ℕ} {a σ D Z d M C ε N β χ ρ δ τ v Q G q R : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {H : Full n} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {F : FlowData a σ}
    {cal : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {η : ℝ} {I₀ : Full n} {a₀ : Specification.Route w H}
    {l : Ed a₀.q} {s₁ s₂ : ℝ} {e f : LocalEdge P} {p : LocalTestParams}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal A w.p Λ d M P)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p P.N)
    (left : label a₀.q l = name e) (ml : l ∈ internal a₀)
    (off : ¬Marks.marked F.base A.ψ e)
    (plain : ¬Marks.marked F.base A.ψ f)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀)

open TreeVolume (Config)
variable {I : Type} [Fintype I] {ν : I → Measure RoughPin}
    {E : Set (Config I × PhasePoint)} {K J C₀ D₀ M₀ : ℝ≥0∞} {y gain b : ℝ}

def rootPrice (cal : Calibration B) (A : Graph.Settings) (e : LocalEdge P) (mark : Bool) :=
  if mark then (central cal A e)⁻¹ else (Dates.mass B A e)⁻¹

def extra (cal : Calibration B) (A : Graph.Settings) (n : ℕ) (mark : Bool) :=
  if mark then ENNReal.ofReal (normLoss cal A n) else 1

include reg hit in
lemma root_bound (qp : 0 < Q) (low : Q/2 ≤ e.initialScale) (mark : Bool) :
    ENNReal.ofReal (rootPrice cal A e mark) * power n (10*p.chi) ≤
      budget n p Q (extra cal A n mark) := by
  have np : 0 < (n:ℝ) := reg.size ▸ P.hN
  apply mul_le_mul_left
  rw [mul_assoc, power, ←ENNReal.ofReal_mul (by positivity : 0 ≤ 4/Q^2)]
  cases mark
  · rw [extra,ite_eq_right (by decide),one_mul]
    exact ENNReal.ofReal_le_ofReal (lower np qp low hit.high)
  rw [extra,ite_eq_left rfl,←ENNReal.ofReal_mul
    (show 0 ≤ normLoss cal A n by unfold normLoss; positivity [Outer.share_pos cal A])]
  exact ENNReal.ofReal_le_ofReal (central_rate reg hit qp low).2

include reg hit in
omit [Fintype I] in
theorem compare (qp : 0 < Q) (low : Q/2 ≤ e.initialScale) (mark : Bool)
    (i j : I) {x : Config I} {U : Set RoughPin} {S : Set PhasePoint}
    (pin : x.1 i ∈ U) (root : x.2 ∈ S)
    (paid : G ≤ IntervalDetails.factor A p n (x.1 i).1 (x.1 j).1) :
    ENNReal.ofReal (rootPrice cal A e mark) * power n (10*p.chi) * ENNReal.ofReal G ≤
      integrand A p n Q (extra cal A n mark) i j U S x := by
  rw [integrand,joint,ite_eq_left pin,indicator_of_mem root,mul_one]
  exact mul_le_mul' (root_bound reg hit qp low mark) (ENNReal.ofReal_le_ofReal paid)

include reg in
theorem fresh_bound (loc : |s₁-centre e| ≤ span n p)
    (x : s₂ ∈ IntervalDetails.freshWindow A p e f) :
    ENNReal.ofReal (IntervalDetails.newRate F.base A p f) ≤
      power n (10*p.chi) * ENNReal.ofReal (IntervalDetails.factor A p n s₁ s₂) := by
  have b := IntervalDetails.new_bound reg p f
  rw [reg.size] at b
  rw [power,←ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (b.trans (mul_le_mul_of_nonneg_left
    (IntervalDetails.replaced A loc x.1.1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end
end CoulombR12.WindowPayment
