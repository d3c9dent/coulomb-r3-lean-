import CoulombR12.AnchorMeasure.Shift
import CoulombR12.VelocityPath.Shift
import CoulombR3.Section3.AnchorMount
import CoulombR3.Section3.WindowCycle

/-! Uniform unforced approximation of vertices with only light incident edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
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

lemma widen (nn : 1 ≤ (n:ℝ)) (cp : 0 ≤ χ) :
    Restoration.R χ n ≤ boxScaleP0 n χ := by
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le nn)]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith only [cp] :
    -(1/2:ℝ)+χ ≤ -(1/2:ℝ)+3*χ)

structure Light (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (χ : ℝ) (P : GroupSystem n) : Prop where
  actual : Actual F.base P
  trace : Restore.Ready w F.base A.A χ P
  beta : w.β ≤ χ
  one : 1 ≤ (n:ℝ)

variable (fr : Light F w A χ P)
include fr in
lemma smooth (o : untouched w F.base A.A χ P i ∅) :
    Smooth F w P i (boxScaleP0 n χ) := by
  have h := fr.actual
  have b (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      ‖Restore.unpaid F.base P i t‖ ≤ VelocityPath.charge w * boxScaleP0 n χ := by
    have u : i ∉ (∅ : Finset (Fin n)) := by simp
    have g := Restore.oneward h fr.trace u o fr.beta fr.one ht
    rw [←Restore.from_zero h u ht,Finset.sum_empty,sub_zero,restFee,
      Finset.card_empty,Nat.cast_zero,add_zero] at g
    exact g.trans (mul_le_mul_of_nonneg_left (widen fr.one (w.hβ.le.trans fr.beta))
      (VelocityPath.cp w).le)
  intro s hs
  have z := Successive.flight h b (history P 0 i) hs
  rw [sub_self,norm_zero,zero_add] at z
  rw [dist_eq_norm,←Initial.reference F ⟨hs.1,hs.2.trans h.stop⟩,errorFee]
  exact z.trans_eq (by ring)

end
end CoulombR12.ChordFlight
