import CoulombR12.ChordData.Sharp
import CoulombR12.Fan.Prices

/-! Time shear and the small relative velocity exclusion at the physical measurement resolution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordData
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (PinsAt mem spoke_name spoke_adj idx_ne)
open IntervalVolume (Plain)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here)
open VelocityTest (lag)
open RepeatPins (orient orient_time)
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {q e : RoughPin} {r D₁ C₁ : ℝ} {I₀ : Full n}

structure Scale (F : FlowData a σ) (v : ℝ) (n : ℕ) : Prop where
  nn : 1 ≤ (n:ℝ)
  pin : boxScaleP0 n v ≤ sharp n
  vel : 2*sharp n + floorV n ≤ slow n
  neg : (1+2*F.base.C0+2)*here n ≤ lag n^2

lemma scales (F : FlowData a σ) (d : 3*v ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, Scale F v n := by
  filter_upwards [eventually_ge_atTop 1,
    Fan.absorb 4 (by norm_num : -(0.4998:ℝ) < -0.00005),
    Fan.absorb 2 (by norm_num : -(0.0001:ℝ) < -0.00005),
    Fan.absorb (1+2*F.base.C0+2) (by norm_num : -(1/5:ℝ) < -(3/100:ℝ)*2)]
    with n hn a₁ a₂ a₃
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine ⟨nn,?_,?_,?_⟩
  · rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn)]
    exact Real.rpow_le_rpow_of_exponent_le nn (by linarith only [d])
  · unfold sharp floorV slow
    linarith only [a₁,a₂]
  rw [lag,←Real.rpow_mul_natCast (zero_le_one.trans nn),Nat.cast_ofNat]
  exact a₃

lemma weaker_pin (nn : 1 ≤ (n:ℝ)) : sharp n ≤ here n :=
  Real.rpow_le_rpow_of_exponent_le nn (by norm_num)

lemma allow (b : Scale F v n) (pt : ForceTree.Point F A hn hc i l e.1 d)
    (u : ‖e.2 - Restoration.segment P i l e.1‖ ≤ 2*boxScaleP0 n v)
    (dp : d ≤ 1/100000) (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x₁.val) :
    Route.Permit (lag n) e := by
  have c : 1 ≤ 1+2*F.base.C0 := by linarith [F.base.hC0]
  have q := ForceTree.shear tr pt (RepeatPins.scale (by linarith only [dp])) start₀ c (by linarith)
  intro s
  rw [min_eq_left s.le] at q
  have z : |e.1| ≤ 1 := by
    have y : -(1:ℝ) ≤ -P.pulseInitialWindow i l a :=
      neg_le_neg ((min_le_left ..).trans (F.haT.trans F.hT))
    exact abs_le.mpr ⟨y.trans pt.date,by linarith⟩
  rw [Prod.norm_def] at u
  have g : ‖e.2.2 - P.vRel i l (pin e.1)‖ ≤ 2*here n :=
    (max_le_iff.mp u).2.trans (mul_le_mul_of_nonneg_left
      (b.pin.trans (weaker_pin b.nn)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add ..).trans (add_le_add_left g _)) (abs_nonneg e.1)).trans ?_
  rw [mul_add]
  have j := mul_le_of_le_one_left (by unfold here; positivity : 0 ≤ 2*here n) z
  exact (add_le_add j q).trans (by linarith only [b.neg])

end
end CoulombR12.ChordData
