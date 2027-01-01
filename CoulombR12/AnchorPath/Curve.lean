import CoulombR12.AnchorPath.Isolated
import CoulombR12.Fork.Pins

/-! Integrate an L1 acceleration on the full interval. The resulting trajectory has bounded velocity variation and tracks its stopped approximation. -/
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

variable {g : ℝ → R3} {z : PhasePoint}
def speed (v : R3) (g : ℝ → R3) (t : ℝ) := v + ∫ s in (0:ℝ)..t, g s
def curve (z : PhasePoint) (g : ℝ → R3) (t : ℝ) : PhasePoint :=
  (z.1 + ∫ s in (0:ℝ)..t, speed z.2 g s, speed z.2 g t)

lemma speed_cont (v : R3) (b : Integrable g) : Continuous (speed v g) :=
  continuous_const.add (b.continuous_primitive 0)

lemma parent (b : Integrable g) (z : PhasePoint)
    (cost : (∫ u, ‖g u‖) ≤ C) (start : ‖z.2‖ ≤ D)
    (total : D+C ≤ Y) : Fork.Parent σ Y (curve z g) := by
  have w := speed_cont z.2 b
  have s : C ≤ Y := by linarith only [total,start,norm_nonneg z.2]
  have v : (0:ℝ) ≤ ∫ u, ‖g u‖ := integral_nonneg (fun _ => norm_nonneg _)
  have m (a : ℝ) (h : 0 ≤ a) : (∫ u in (0:ℝ)..a, ‖g u‖) ∈ Icc 0 C := by
    rw [intervalIntegral.integral_of_le h]
    exact ⟨integral_nonneg (fun _ => norm_nonneg _),
      (setIntegral_le_integral b.norm (Eventually.of_forall (fun _ => norm_nonneg _))).trans cost⟩
  have p := intervalIntegral.continuous_primitive (fun a b => w.intervalIntegrable a b (μ:=volume)) 0
  refine ⟨v.trans (cost.trans s),(continuous_const.add p).prodMk w,?_,?_,
    fun a => ∫ u in (0:ℝ)..a, ‖g u‖,?_⟩
  · intro a ha
    exact (norm_add_le ..).trans ((add_le_add start
      (intervalIntegral.norm_integral_le_integral_norm ha.1 |>.trans (m a ha.1).2)).trans total)
  · intro a _ c _
    change z.1 + (∫ t in (0:ℝ)..c, speed z.2 g t) - (z.1 + ∫ t in (0:ℝ)..a, speed z.2 g t) = _
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (w.intervalIntegrable ..) (w.intervalIntegrable ..)
  intro a ha
  refine ⟨⟨(m a ha.1).1,(m a ha.1).2.trans s⟩,fun c _ ac => ?_⟩
  change dist (speed z.2 g c) (speed z.2 g a) ≤ _
  rw [dist_eq_norm,speed,speed,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left b.intervalIntegrable b.intervalIntegrable,
    intervalIntegral.integral_interval_sub_left b.norm.intervalIntegrable b.norm.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_integral_norm ac

lemma track (x : Physical P) (h : P.t₁ ≤ 1) (b : Integrable g)
    (v : ∀ t ∈ Icc 0 P.t₁, ‖P.v i t - speed (P.v i 0) g t‖ ≤ Y) :
    ∀ t ∈ Icc 0 P.t₁, dist (history P t i) (curve (history P 0 i) g t) ≤ Y := by
  intro t ht
  have a : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,x.nn⟩
  have m := uIcc_subset_Icc a ht
  have d := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun s => P.v i s - speed (P.v i 0) g s) (a:=0) (b:=t)
    (fun s hs => v s (m (uIoc_subset_uIcc hs)))
  have c : ContinuousOn (P.v i) (Icc 0 P.t₁) := by rw [←x.zero]; exact P.hv_cont _
  rw [intervalIntegral.integral_sub (c.mono m).intervalIntegrable
    ((speed_cont _ b).intervalIntegrable ..),
    ←P.hx_int i _ (x.zero.symm ▸ a) _ (x.zero.symm ▸ ht),sub_zero,abs_of_nonneg ht.1] at d
  rw [dist_eq_norm,Prod.norm_def]
  refine max_le ?_ (v t ht)
  change ‖P.x i t - (P.x i 0 + ∫ s in (0:ℝ)..t, speed (P.v i 0) g s)‖ ≤ _
  rw [←sub_sub]
  exact d.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (v _ ht)) (ht.2.trans h))

end
end CoulombR12.AnchorPath
