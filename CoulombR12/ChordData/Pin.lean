import CoulombR12.ChordData.Scale

/-! A positive ordinary pin outside the low velocity set identifies a precise physical launch. -/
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

structure Late (P : GroupSystem n) (i l : Fin n) (q : RoughPin) : Prop where
  time : q.1 ∈ Icc 0 P.t₁
  phase : ‖q.2 - (history P q.1 i - history P q.1 l)‖ ≤ 2*sharp n
  near : P.r i l q.1 ≤ sharp n
  speed : floorV n ≤ ‖P.vRel i l q.1‖

def Pin (P : GroupSystem n) (i l : Fin n) (q : RoughPin) :=
  Route.Permit (lag n) q ∧ (0 ≤ q.1 → slow n ≤ ‖q.2.2‖ → Late P i l q)

lemma prove_pin (b : Scale F v n) (pt : ForceTree.Point F A hn hc i l e.1 d)
    (u : ‖e.2 - Restoration.segment P i l e.1‖ ≤ 2*boxScaleP0 n v)
    (dp : d ≤ 1/100000) (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (start₀ : Graph.Start F.base w w.c A.ψ (trial F.extended n) x₁.val) :
    Pin P i l e := by
  refine ⟨allow b pt u dp tr start₀,fun pos f => ?_⟩
  have m : e.1 ∈ Icc 0 P.t₁ := ⟨pos,pt.last⟩
  have g : ‖e.2 - (history P e.1 i - history P e.1 l)‖ ≤ 2*sharp n := by
    have c := u.trans (mul_le_mul_of_nonneg_left b.pin (by norm_num))
    simpa only [Restoration.segment,Restoration.castPin,min_eq_right pos,
      zero_smul,add_zero,pin,max_eq_left pos,Prod.mk.eta] using c
  have vel : floorV n ≤ ‖P.vRel i l e.1‖ := by
    rw [Prod.norm_def] at g
    have h : ‖e.2.2 - P.vRel i l e.1‖ ≤ 2*sharp n := (max_le_iff.mp g).2
    have a := f.trans ((norm_le_norm_sub_add ..).trans (add_le_add_left h _))
    linarith only [b.vel,a]
  exact ⟨m,g,strong_at b.nn (price_at pt dp m) vel,vel⟩

def signed (h : Anchor.Mount a₀) (i : a₀.J.verts) (q : RoughPin) :=
  orient a₀ (h.idx i).val (code a₀ i) q

def Cyclic (h : Anchor.Mount a₀) (i : a₀.J.verts) :=
  h.free i ∧ Ring a₀.J (label a₀.q (h.idx i).val)

def Reads (h : Anchor.Mount a₀) (P : GroupSystem n) (g : Ed a₀.q → RoughPin) :=
  ∀ i, Cyclic h i → Pin P (code a₀ i) (code a₀ (h.pred i)) (signed h i (g (h.idx i).val))

end
end CoulombR12.ChordData
