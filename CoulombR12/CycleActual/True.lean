import CoulombR12.CycleActual.Shot

/-! The support, speed floor, drift, and normalized measure bound at a nonzero reading. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleActual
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
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)
open CycleSeat (chart ring view radius factor)
open TreeVolume (actual rate samplePin motion_true phaseDiff)
open Restoration (castPin)
open VelocityTest (code)
open Spread (wave)
variable (x₁ : Point obs cal d M ε v η k b a₀)
    {u₀ v₀ : a₀.J.verts} {p₁ q₁ Y₁ Y₂ : ℝ}

def fee (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings) (n : ℕ) :=
  Spread.fee n σ a A.A (radius F w)

structure Shot (x : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) : Prop where
  pl : (n:ℝ)^(-3:ℝ) ≤ pos x y s
  ph : pos x y s ≤ Spread.tall (radius F w)
  ql : (n:ℝ)^(-(1/3:ℝ)) ≤ vel x y s
  qh : vel x y s ≤ Spread.tall (radius F w)
  drift : CycleLong.trueTime (pos x y s) (vel x y s) s
  phase : wave x.paths a₀ y s ∈
    Lag.box ((radius F w+4)*pos x y s) ((radius F w+4)*vel x y s)
  pays : normAt x y s ≤ ENNReal.ofReal ((x.wt (side a₀ y))⁻¹ * (n:ℝ)⁻¹) *
      ENNReal.ofReal (fee F w A n/(pos x y s^3*vel x y s))

include info in
theorem shot (ch : loose a₀ pair) (ts : s ≤ x₁.paths.t₁) (g : Spread.Sample n (infR F.base w.β) (radius F w) σ a A.A)
    (nz : normAt x₁ pair s ≠ 0) : Shot x₁ pair s := by
  have e := density info x₁ ch ts
  have h := phase info x₁ pair ts
  have t := (obs.first x₁.z.x).first.mem.2
  have r : mark x₁ pair s ≠ 0 := right_ne_zero_of_mul (e ▸ nz)
  have a := (CycleDensity.measured g h (t:=s) (s:=x₁.paths.t₁) r t).2
  have l := Spread.physical_mark g.big g.rad g.min h
  refine ⟨a.pos.1,a.pmax,l.low,a.qmax,a.drift,?_,e.le.trans (mul_le_mul' le_rfl a.bound)⟩
  rcases orient (s:=s) x₁ ch with m|m <;> rw [m]
  · exact a.box
  rw [Lag.box_mem,Prod.fst_neg,Prod.snd_neg,norm_neg,norm_neg]
  exact Lag.box_mem.mp a.box

variable {x₁}

lemma Shot.pp (h : Shot x₁ pair s) : 0 < pos x₁ pair s := by
  have b := obs.hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (Real.rpow_pos_of_pos np _).trans_le h.pl

lemma Shot.qp (h : Shot x₁ pair s) : 0 < vel x₁ pair s := by
  have b := obs.hn
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact (Real.rpow_pos_of_pos np _).trans_le h.ql

end
end CoulombR12.CycleActual
