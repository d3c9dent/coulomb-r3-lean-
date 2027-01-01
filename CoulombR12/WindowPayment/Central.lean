import CoulombR12.WindowPayment.Margins
import CoulombR12.Outer.Sides
import CoulombR12.IntervalDetails.Rough

/-! Mass of the exact specified central time, including the initial prefix. Normalization costs at most a squared logarithm in addition to the inverse physical weight. -/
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

def central (cal : Calibration B) (A : Graph.Settings) (e : LocalEdge P) :=
  (Dates.physical B A e).real (Dates.band e (Outer.centralK cal))

def normLoss (cal : Calibration B) (A : Graph.Settings) (N : ℝ) :=
  Real.log N ^ 2 / Outer.share cal A

include reg hit in
lemma central_mass :
    Dates.mass F.base A e ≤ normLoss cal A n * central cal A e := by
  let app := reg.cert e hit.iso
  have g := Outer.centre_mass A reg.setup app
  have h := Dates.mass_upper A reg.setup.n₃ app
  have lp := Real.log_pos (show 1 < P.N by linarith [reg.setup.n₃])
  have c : 0 < Dates.cost cal A := by
    unfold Dates.cost Calibration.qf
    positivity [cal.cp,cal.hp,cal.pos2,cal.pos3,F.base.hT,A.ap,zero_lt_one.trans_le cal.cq]
  rw [←reg.size]
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left g
    (show 0 ≤ normLoss cal A P.N by unfold normLoss; positivity [Outer.share_pos cal A])))
  unfold normLoss Outer.share
  have := A.ap
  have := cal.lp
  exact le_of_eq (by field_simp)

include reg hit in
theorem central_rate (qp : 0 < Q) (low : Q/2 ≤ e.initialScale) :
    0 < central cal A e ∧
    (central cal A e)⁻¹ ≤ normLoss cal A n * (4/Q^2 * (n:ℝ)^(-1+4*p.chi)) := by
  have h := central_mass reg hit
  have np : 0 < (n:ℝ) := reg.size ▸ P.hN
  have m : 0 < Dates.mass F.base A e :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos np (3/10:ℝ)) hit.big
  have c : 0 < central cal A e := pos_of_mul_pos_right (m.trans_le h)
    (by unfold normLoss; positivity [Outer.share_pos cal A])
  refine ⟨c,le_trans ?_ (mul_le_mul_of_nonneg_left (lower (m:=Dates.mass F.base A e) np qp low hit.high)
    (by unfold normLoss; positivity [Outer.share_pos cal A]))⟩
  rw [←div_eq_mul_inv,le_div_iff₀ m,inv_mul_le_iff₀ c,mul_comm]
  exact h

end
end CoulombR12.WindowPayment
