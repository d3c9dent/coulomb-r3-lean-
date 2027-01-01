import CoulombR12.WindowPayment.Removed

/-! Cancel the squared speed bin against the actual distinguished weight. The dyadic endpoint costs a factor four. -/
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

def fee (A : Graph.Settings) (n : ℕ) (p : LocalTestParams) (Q y : ℝ) :=
  ENNReal.ofReal (4/Q^2) * logCost n A * power n (-1+4*p.chi+y)

lemma lower {m : ℝ} (np : 0 < (n:ℝ)) (qp : 0 < Q) (low : Q/2 ≤ q)
    (large : (n:ℝ)^(1-4*p.chi)*q^2 ≤ m) :
    m⁻¹ ≤ 4/Q^2 * (n:ℝ)^(-1+4*p.chi) := by
  have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2)
    (Real.rpow_nonneg np.le _)).trans large
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [show -1+4*p.chi = -(1-4*p.chi) by ring,Real.rpow_neg np.le]
  field_simp
  ring

lemma fee_bound {m : ℝ} (A : Graph.Settings) (np : 0 < (n:ℝ)) (qp : 0 < Q)
    (low : Q/2 ≤ q) (large : (n:ℝ)^(1-4*p.chi)*q^2 ≤ m) (y : ℝ) :
    tariff A m n y ≤ fee A n p Q y := by
  unfold tariff fee
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (lower np qp low large)) _).trans_eq ?_
  rw [power_plus np,ENNReal.ofReal_mul (by positivity : 0 ≤ 4/Q^2)]
  unfold power
  ac_rfl

lemma cancellation (A : Graph.Settings) (np : 0 < (n:ℝ)) (qp : 0 < Q) (K : ℝ≥0∞) (y gain : ℝ) :
    fee A n p Q y * (K * ENNReal.ofReal (Q^2) * power n gain) =
      K * ENNReal.ofReal 4 * logCost n A * power n (-1+4*p.chi+y+gain) := by
  have g : ENNReal.ofReal (4/Q^2) * ENNReal.ofReal (Q^2) = ENNReal.ofReal 4 := by
    rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ 4/Q^2),
      div_mul_cancel₀ _ (by positivity)]
  unfold fee
  rw [power_plus np (x:=-1+4*p.chi+y) (y:=gain),←g]
  ac_rfl

end
end CoulombR12.WindowPayment
