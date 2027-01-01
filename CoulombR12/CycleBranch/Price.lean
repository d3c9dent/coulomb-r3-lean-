import CoulombR12.CycleBranch.Entry

/-! Conditional cost of an endpoint, with every other pin and the relocated phase held fixed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBranch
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
open ChordFlight (Quiet Same idx_ne distinct self_pred)
open ChordData (signed)
open SelectedPins (pin)
open CycleBase (zone pins)
variable {u₂ u₄ : a₀.J.verts} {R₀ : Set RoughPin} {q₄ : RoughPin}
  (free : h.free u₂) (calm : Quiet h {u₂} u₄) (edge₀ : loose a₀ (u₂,u₄))

def SampleAt (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η χ : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (h : Anchor.Mount a₀) (o : Bool)
    (L : Volume.Shell a₀.q) (u : a₀.J.verts) (p : PhasePoint) (f : PinsAt a₀)
    (q : RoughPin) (x : X) (g : Ed a₀.q → RoughPin) (r : PhasePoint) :=
  DataAt obs cal d M ε v η χ k b J₁ h o L x g r ∧
    (∀ i : internal a₀, g i.val = update f (atPin h u) q i) ∧
      p ∈ closedBall (history (obs.paths x) 0 (code a₀ (base h))) (boxScaleP0 n v)

variable {x₃ : X} {q₅ : RoughPin}
    (a₁ : SampleAt obs cal d M ε v η χ k b J₁ h o L u₂ p₂ y₄ q₄ u₃ g z₁)
    (a₂ : SampleAt obs cal d M ε v η χ k b J₁ h o L u₂ p₂ y₄ q₅ x₃ g' z₂)

include z free a₁ in
lemma given :
    ChordFlight.PinsAt h v p₂ 0 (y₄ (slot h)) (obs.paths u₃) g g := by
  refine ⟨?_,?_,fun _ _ _ => rfl⟩
  · have a := a₁.2.2
    unfold VelocityTest.code at a
    rw [father] at a
    exact a
  rw [ite_eq_right (off z _ (ChordFlight.mem h.slot)).2]
  exact (a₁.2.1 (slot h)).trans (update_of_ne (separate free).symm _ _)

include z frame free calm a₁ a₂ in
lemma common :
    Triangle.common (obs.paths u₃) (obs.paths x₃) (code a₀ (h.pred u₂)) (code a₀ u₄) := by
  have e := ChordFlight.linked_sparse frame.ready a₁.1.data a₂.1.data frame.lim
    (plain z h) a₁.1.sparse.upper a₂.1.sparse.upper (given z free a₁) (given z free a₂)
  have s : Same h {u₂} g g' := by
    intro i hi ne
    have d : atPin h i ≠ atPin h u₂ := fun e =>
      distinct hi free (show i ≠ u₂ from ne) (congrArg (fun i : internal a₀ => i.val) e)
    exact (a₁.2.1 (atPin h i)).trans ((update_of_ne d _ _).trans
      ((update_of_ne d _ _).symm.trans (a₂.2.1 (atPin h i)).symm))
  have u := (facts z frame a₁.1).free
  have v := (facts z frame a₂.1).free
  exact ⟨(ChordFlight.compare u v e (self_pred free) s (Seeds.size z.small)).mono
      frame.sizes.shared,
    (ChordFlight.compare u v e calm s (Seeds.size z.small)).mono frame.sizes.shared⟩

include z pay info full frame free calm edge₀ in
theorem section_bound (live : ∀ q ∈ R₀, ∃ r, (p₂,r,update y₄ (atPin h u₂) q) ∈
    zone obs cal d M ε v η χ k b a₀ o h.slot.val L (base h)) :
    laws w cal A v L a₀.F (h.idx u₂).val R₀ ≤ power n (-Initial.ud) := by
  let U := signed h u₂ '' R₀
  have ft (e : U) : ∃ q x g r, signed h u₂ q = e.val ∧
      SampleAt obs cal d M ε v η χ k b J₁ h o L u₂ p₂ y₄ q x g r := by
    obtain ⟨q,m,e'⟩ := e.property
    obtain ⟨r,a⟩ := live q m
    obtain ⟨x,g,t,w⟩ := CycleBase.physical pay info full z.co.proper a
    exact ⟨q,x,g,r,e',t,w⟩
  choose q x g r sign acts using ft
  refine SelectedPins.price_one frame.ready frame.len (plain z h) frame.sizes L free
    frame.one (code a₀ u₂) (code a₀ (h.pred u₂)) (code a₀ u₄) R₀ (fun e => obs.paths (x e))
    (chk:=frame.chk) (m:=m) ?_ (fun e e' => common z frame free calm (acts e) (acts e'))
  intro e
  have d : g e (h.idx u₂).val = q e :=
    ((acts e).2.1 (atPin h u₂)).trans (update_self ..)
  have a := trace z frame free calm edge₀ (acts e).1
  unfold SelectedPins.pin at a
  rw [d,sign] at a
  exact a

end
end CoulombR12.CycleBranch
