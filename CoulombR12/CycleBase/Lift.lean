import CoulombR12.CycleCentre.Result

/-! Uniform original-root volume for a specified vertex of the retained cycle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBase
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
open CycleActual (Slot normAt fee)
open CycleGuide (Data Light Safe tol mult Localized tol_pos)
open Spread (Bin bin tall)
open CycleSeat (watch ticket)
open CycleChance (chance)
variable {i₀ : ℕ}
open CycleBins (Rate Good Change Takes)
open CycleActual (leg)
open Spread (exceeds ringOf self_mem ring_mk)
variable (ch : loose a₀ pair) {Y₀' : Set ℝ}
open Spread (Mild Layout)
open CycleBins (Grid Funds degree radiusMax)
open Returns (Buffered Subpower)
open Comparison (region)
open TreeVolume (markFee markFee_pos boundsR)
open CycleSeat (factor radius)
variable {α : ℝ}
open CycleBins (Jfac allowance openFee heldFee)
open CycleRetiming (positive)
open CycleFunds (Accepted)
open TreeVolume (OnPath)
variable {B₀ : ℝ} {p₃ : Pins.Times n} {i₅ r₁ h₁ e₁ : ℝ}
open CycleInvoice (Price alpha beta tax)
open VelocityTest (keptSet imageEdge upEdge downEdge)
open Reduction Coordinates.Replay
open Reduction.Blocks (embed_inj)
open FirstEquality (part mem_retained)
variable {f₁ f₂ i₆ j₂ : Sym2 (Fin n)} {M₁ M₂ B₁ : ℝ}
variable (rk : graphNullity (graphOf a₀).coe ≤ 1)
open Spread (onEdges_eq inner_loop retained_of_ne)
open Coordinates.Range (Given)
open CycleTree (At eq_at le_at at_le top runner debt available eligible expo big)
open VelocityTest (Two)
open CycleActual (leg)
open Passages.Individual (Isolated)
open CycleLarge (cutoff Policy Rare limits scale debt_nn Sparse)
open CycleCoarse (Hot Cold)
variable (pol : Policy w θ v η τ) (price : Price F w A k η τ n)
    (sp : Sparse x₁) (cold : ¬Hot x₁.z)
variable {h : Anchor.Mount a₀}
    {g g' : Ed a₀.q → RoughPin} {u₃ : X}
open ChordSection (mask)
open CycleCoarse (internal_edge)
open Admission (witnesses extract origin Sources)
open IntervalVolume (Plain)
variable (frame : Info obs cal d M ε v η χ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
open CycleSparse (High pool field stamp)
open RootMove (PinsAt)
open Interior (overhead)
open CycleCentre (admitted Allows)
variable {p₂ : PhasePoint} {y₄ : PinsAt a₀} {root : a₀.J.verts}
    {f₄ : Space a₀ → ℝ≥0∞}

abbrev zone (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (o : Bool) (j : Ed a₀.q)
    (L : Volume.Shell a₀.q) (root : a₀.J.verts) :=
  admitted (field obs cal d M ε v η χ k b a₀ o j L)
    (extract a₀) (origin a₀ root.val) (boxScaleP0 n v)

abbrev pins (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (v : ℝ) {H : Full n} (a₀ : Specification.Route w H) (L : Volume.Shell a₀.q) :=
  Measure.pi fun i : internal a₀ => laws w cal A v L a₀.F i

def actual (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (a₀ : Specification.Route w H) (o : Bool) (j : Ed a₀.q)
    (L : Volume.Shell a₀.q) (root : a₀.J.verts) (p : PhasePoint) (f : PinsAt a₀)
    (z : PhasePoint) :=
  ∃ x : X, ∃ g : Ed a₀.q → RoughPin,
    CycleSparse.Path obs cal d M ε v η χ k b J₁ a₀ o j L x g z ∧
    (∀ i : internal a₀, g i.val = f i) ∧
    p ∈ closedBall (history (obs.paths x) 0 (code a₀ root)) (boxScaleP0 n v)

include pay info pr full in
lemma physical (h : (p₂,z₁,y₄) ∈ zone obs cal d M ε v η χ k b a₀ o j L root) :
    actual obs cal d M ε v η χ k (b+1) (J₁ ∩ Initial.inner F S n) a₀ o j L root p₂ y₄ z₁ := by
  obtain ⟨y,h,e,u⟩ := h
  let g := (Seeds.extend (internal a₀) (z₁,y₄)).1
  have m : read (internal a₀) (g,z₁) = (z₁,y₄) := Seeds.read_extend (D₂:=internal a₀) _
  obtain ⟨x,g',r,t,s⟩ := CycleSparse.source pay info full pr y h (e.trans m.symm)
  refine ⟨x,g',r,fun i => (t _ i.property).trans (congrFun (congrArg Prod.snd m) i),?_⟩
  exact (s root.val) ▸ u

include pay info pr full in
lemma volume_old (p : PhasePoint) (y : PinsAt a₀) :
    volume {z | (p,z,y) ∈ zone obs cal d M ε v η χ k b a₀ o j L root} ≤
      Interior.size (boxScaleP0 n v) * power n (overhead A v) := by
  rw [← Interior.normalize (zero_lt_one.trans_le info.ready.limit.n₁)]
  let g := (Seeds.extend (internal a₀) (0,y)).1
  have m : read (internal a₀) (g,0) = (0,y) := Seeds.read_extend (D₂:=internal a₀) _
  refine Interior.fibre (p:=p) (L:=L) (o:=o) (g:=g) (β:=β) info.ready pr le_rfl root.property ?_
  intro z h
  obtain ⟨x,q,r,t,u⟩ := physical pay info full pr h
  exact ⟨obs.paths x,obs.hn,obs.hc x,q,r.data,fun i hi =>
    (t ⟨i,hi⟩).trans (congrFun (congrArg Prod.snd m.symm) ⟨i,hi⟩),u⟩

end
end CoulombR12.CycleBase
