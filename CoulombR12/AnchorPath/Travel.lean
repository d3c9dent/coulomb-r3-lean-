import CoulombR12.AnchorPath.Curve
import CoulombR12.AnchorPath.Cells

/-! A trajectory of bounded velocity variation obtained by integrating the field and the retained mutual force, continued freely past the stop. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorPath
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
open ChordFlight (Light)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here spanR)
open Restoration (single one_cont)
open scoped Interval
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {s₀ t₀ u r D₁ C₁ Y B₁ : ℝ} {I₀ : Full n} {e : LocalEdge P}
    {B : VlasovBackground}

def cost (w : Coordinates.Range) (cal : Calibration B) :=
  spanR B w.β + (B.Emax + Centres.kick cal)

lemma cost_one (w : Coordinates.Range) (cal : Calibration B) : 1 ≤ cost w cal :=
  (TreeVolume.boundsR B w.β).1.trans (le_add_of_nonneg_right
    (add_nonneg B.hEmax (Centres.kick_pos cal).le))

def chart (w : Coordinates.Range) := 1+1+2*(bulkK0 w.β:ℝ)

def Track (w : Coordinates.Range) (cal : Calibration B) (χ : ℝ)
    (P : GroupSystem n) (i : Fin n) :=
  ∃ X, Fork.Parent B.T (cost w cal) X ∧ ∀ t ∈ Icc 0 P.t₁,
    dist (history P t i) (X t) ≤ chart w * boxScaleP0 n χ

lemma field (m : Actual B P) (i : Fin n) :
    (∫ t in Icc 0 P.t₁, ‖Restore.fieldAt B P i t‖) ≤ B.Emax := by
  have f := (Restore.fc m.ph m.stop i).integrableOn_compact (μ:=volume) isCompact_Icc
  have k : IntegrableOn (fun _ : ℝ => B.Emax) (Icc 0 P.t₁) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine (setIntegral_mono_on f.norm k measurableSet_Icc
    (fun t _ => B.hE_bound_global t (P.x i t))).trans ?_
  rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left m.ph.nn,smul_eq_mul]
  exact mul_le_of_le_one_left B.hEmax (m.stop.trans B.hT_le_one)

lemma travel {cal : Calibration B} (m : Actual B P)
    (initial : ‖P.v i 0‖ ≤ spanR B w.β)
    (g : ℝ → R3) (c : ContinuousOn g (Icc 0 P.t₁))
    (paid : (∫ t in Icc 0 P.t₁, ‖g t‖) ≤ Centres.kick cal)
    (u : ∀ t ∈ Icc 0 P.t₁, ‖Restore.unpaid B P i t - ∫ s in (0:ℝ)..t, g s‖ ≤
      chart w * boxScaleP0 n χ) : Track w cal χ P i := by
  let J := Icc (0:ℝ) P.t₁
  let f := Restore.fieldAt B P i
  let h := J.indicator (f+g)
  have fc : ContinuousOn f J := Restore.fc m.ph m.stop i
  have int := (fc.add c).integrableOn_compact (μ:=volume) isCompact_Icc
  have b : Integrable h := int.integrable_indicator measurableSet_Icc
  have k : (∫ t, ‖h t‖) ≤ B.Emax + Centres.kick cal := by
    rw [show (fun t => ‖h t‖) = J.indicator (fun t => ‖(f+g) t‖) by
      ext t; by_cases a : t ∈ J <;> simp [h,a],integral_indicator measurableSet_Icc]
    have fi := (fc.integrableOn_compact (μ:=volume) isCompact_Icc).norm
    have gi := (c.integrableOn_compact (μ:=volume) isCompact_Icc).norm
    refine (integral_mono int.norm (fi.add gi) (fun t => norm_add_le _ _)).trans ?_
    simp only [Pi.add_apply,integral_add fi gi]
    exact add_le_add (field m _) paid
  refine ⟨_,parent b (history P 0 i) k initial le_rfl,track m.ph
    (m.stop.trans B.hT_le_one) b ?_⟩
  intro t ht
  have j := uIcc_subset_Icc (show (0:ℝ) ∈ J from ⟨le_rfl,m.ph.nn⟩) ht
  have a : (∫ r in (0:ℝ)..t, h r) = (∫ r in (0:ℝ)..t, f r) + ∫ r in (0:ℝ)..t, g r :=
    (intervalIntegral.integral_congr (g:=fun s => f s + g s)
      (fun _ e => indicator_of_mem (j e) _)).trans
      (intervalIntegral.integral_add (fc.mono j).intervalIntegrable (c.mono j).intervalIntegrable)
  rw [speed,a,←sub_sub,←sub_sub]
  exact u t ht

end
end CoulombR12.AnchorPath
