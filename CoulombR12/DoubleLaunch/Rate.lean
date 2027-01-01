import CoulombR12.DoubleLaunch.Measure

/-! Absorb both logarithmic density losses for the two ordinary readings. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit far margin margin₂)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ ν : Measure R3} {U : Set (RoughPin × RoughPin)}
    {z : Fin n} {f : RoughPin} {u : ℝ}
    {line : Bool} {G : Density T}

open Jump (Order)
lemma pay_order (a T R K : ℝ) :
    Order (-(0.00005:ℝ)) (pay a T R K) := by
  have p := Order.coeff (Route.toll a T R) (-(0.00005:ℝ))
  have q := Order.num (Route.mass a T R)
  have v := Order.coeff K ((-(0.1:ℝ))*0.01)
  refine ((((p.mul q).add (q.mul p)).add v).weaken (t:=-(0.00005:ℝ)) (by norm_num)).congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N e
  simp only [pay,ChordData.slow,far,Real.rpow_mul e.le]

def Affordable (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (n : ℕ) :=
  let R := Volume.extent w F.base
  let L := RepeatMeasure.logFactor F w A n
  far n ≤ T ∧ ∃ K, Estimate F (AnchorPath.cost w cal) R K ∧
    L*L*pay a T R K n ≤ ENNReal.ofReal ((n:ℝ)^(-Initial.ud))

theorem affordable (F : FlowData a T) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) : ∀ᶠ n : ℕ in atTop, Affordable F w cal A n := by
  obtain ⟨K,_,k₀⟩ := estimate F (zero_le_one.trans (AnchorPath.cost_one w cal))
    (Volume.extent_pos w F.base)
  have g := Triangle.log_order F w A
  have c := ((g.mul g).mul (pay_order a T (Volume.extent w F.base) K)).absorb
    (by norm_num [Jump.logExp,Initial.ud] : _ < -Initial.ud)
  have t := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.1)).eventually
    (gt_mem_nhds (F.ha.trans_le F.haT))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually c,
    tendsto_natCast_atTop_atTop.eventually t] with n h ht
  exact ⟨le_of_lt ht,K,k₀,h⟩

end
end CoulombR12.DoubleLaunch
