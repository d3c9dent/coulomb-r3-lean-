import CoulombR12.PairTree.Integral

/-! Cancellation of the inflated graph weight and the block density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTree
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

open PairStage (Entry Captured Lone)
open OtherEdge (AtMark)
open VelocityTest (keptSet)
open Flight (adjusted_pos)
open FirstEquality (mem_label)
variable (z : Entry obs ε η k a₀) (rk : graphNullity (graphOf a₀).coe = 0)
    (main : label a₀.q j = name z.e)
    (atM : AtMark z j) {i₀ : Sym2 (Fin n)}

open Restriction (localCost)
open TreeVolume (Config pack)
variable {B₀ K : ℝ≥0∞} {J₀ : ℕ} {E : Set (PhasePoint × RoughPin)}
    (abo : Volume.OrdinaryFees w F.base A n) (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (sz : (internal a₀).card ≤ J₀)
    (mj : j ∈ internal a₀) (pl : Plain a₀ j)

def launchSet (F : FlowData a σ) (A : Graph.Settings)
    (S : Threshold W (Initial.law F.extended)) (n : ℕ) :=
  FullMark.discard ⁻¹' starting F A S n

lemma launchSet_meas : MeasurableSet (launchSet F A S n) :=
  start_meas.preimage (measurable_fst.prodMk measurable_snd.snd)

lemma cancel (F : FlowData a σ) (A : Graph.Settings) (np : 0 < (n:ℝ)) (q : ℝ) :
    FullMark.inverse F.base A n q * ENNReal.ofReal ((n:ℝ)*Volume.flat F.base A n q) ≤
      ENNReal.ofReal 2 * power n 1 := by
  unfold FullMark.inverse Volume.flat FirstEquality.power
  rw [Real.rpow_one,←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  by_cases a : 0 < q
  · rw [←ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    field_simp
  rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt a)) (by positivity)),zero_mul]
  exact bot_le

def amount (F : FlowData a σ) (A : Graph.Settings) (j : Ed a₀.q) (δ : ℝ)
    (L : Volume.Shell a₀.q) := FullMark.inverse F.base A n (L.speed j) * power n (-δ)

theorem packed (cal : Calibration F.base) (v : ℝ) (L : Volume.Shell a₀.q) (pair : paired a₀.q j)
    (np : 0 < (n:ℝ)) (cost : volume (starting F A S n) ≤ power n (-2+61*A.ψ)) :
    amount (a₀:=a₀) F A j δ L *
        (volume.prod (laws w cal A v L a₀.F j)) (launchSet F A S n) ≤
      ENNReal.ofReal 2 * power n (-1+61*A.ψ-δ) := by
  have h := (FullMark.packed w cal A v L a₀.F j pair (launchSet F A S n)).trans
    (mul_le_mul_right ((measure_mono (image_preimage_subset _ _)).trans cost) _)
  refine (mul_le_mul_right h (amount (a₀:=a₀) F A j δ L)).trans ?_
  rw [amount,mul_mul_mul_comm]
  refine (mul_le_mul_left (cancel F A np _) _).trans_eq ?_
  rw [mul_assoc,←power_plus np,←power_plus np]
  congr 2
  ring

end
end CoulombR12.PairTree
