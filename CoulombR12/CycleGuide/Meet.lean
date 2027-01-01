import CoulombR12.CycleGuide.Box

/-! A true nonzero density gives a hit at its dyadic position, velocity and span scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleGuide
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
open CycleActual (snap date tree_date date_ok)
open CycleVisit (coast seeds)
open CycleShift (sep Aligned NearPath Tame Follows)
open TreeVolume (lost truth datum)
open VelocityTest (place rootAt)
open Spread (stem)
variable {j₁ : Core a₀.q a₀.J}
open TreeVolume (Down)
open Specification (twig_parent)
open CycleAlign (start dev Room)
open VelocityPath (Controlled Smooth errorFee)
open VelocityTest (radExp)
open Specification (insideCost)
open CycleShift (amp)
open Marks (raw)
open CycleActual (Shot pos vel)
variable {U : ℝ}

variable (g : Data F S w A τ (lim w.g k η+1) n D₀)
    (pη : 0 < η) (mx : η ≤ χ) (q : Light x₁ χ) (safe : Safe a₀ v χ)

structure Localized (x : Point obs cal d M ε v η k b a₀)
    (pair : a₀.J.verts × a₀.J.verts) (t₁ : Pins.Times n) (δ U p q : ℝ) : Prop where
  dp : 0 < δ
  ds : δ ≤ 1
  low : 2*δ ≤ spread a₀ t₁ pair
  high : spread a₀ t₁ pair ≤ 4*δ
  up : 0 < p
  vp : 0 < q
  p₁ : p ≤ max (pos x pair (t₁ (side a₀ pair))) (δ*U)
  p₂ : max (pos x pair (t₁ (side a₀ pair))) (δ*U) ≤ 2*p
  q₁ : q ≤ vel x pair (t₁ (side a₀ pair)) + U
  q₂ : vel x pair (t₁ (side a₀ pair)) + U ≤ 2*q

abbrev mult (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) :=
  CycleVisit.widen F (width F w l)

include pay info caps full g pη mx q safe in
theorem meet (small : χ ≤ 1-3*τ) (ch : loose a₀ pair) (slot : CycleActual.Slot x₁ pair p)
    (shot : Shot x₁ pair (p (side a₀ pair)))
    (m : Localized x₁ pair p δ (tol n χ τ) Y₁ Y₂)
    (room : Room x₁ pair (δ*tol n χ τ)) :
    CycleVisit.Meet (chart a₀) F pair.1 pair.2 ch.len (snap x₁) D₀ (p (side a₀ pair)) δ
      (mult F w (lim w.g k η+1)) (width F w (lim w.g k η+1)) (tol n χ τ)
      (pos x₁ pair (p (side a₀ pair))) (vel x₁ pair (p (side a₀ pair))) Y₁ Y₂ := by
  have b₁ := guide pay info caps full x₁ g pη mx q safe
  have p := (tol_pos (n1 (obs:=obs)) χ τ).le
  have pos₁ := (le_max_left ..).trans m.p₂
  have pos₂ := (le_max_right ..).trans m.p₂
  refine ⟨CycleActual.live pay info x₁ ch slot m.low m.high,within info x₁ g b₁ small,
    m.dp,m.ds,one ..,le_rfl,m.up,m.vp,shot.qp,p,pos₁,pos₂,m.q₁,m.q₂,g.short,shot.drift,?_⟩
  have t := slot.time
  have d := close_pos pay info x₁ slot b₁ p m.high m.low m.dp room
  have r := enclose (show 1 ≤ radius F w from (TreeVolume.boundsR ..).1) shot.phase d
    (b₁ pair.1 _ t) (b₁ pair.2 _ t) pos₁ pos₂ m.q₂ m.up m.vp shot.qp
  unfold dev CycleShift.sep wave at r
  rw [sub_sub_sub_comm,sub_add_cancel] at r
  exact r

end
end CoulombR12.CycleGuide
