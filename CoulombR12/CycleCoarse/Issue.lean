import CoulombR12.CycleCoarse.Invoice

/-! Both outer choices allow the full-tree coarse estimate with no omitted time penalty. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCoarse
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
open CycleLarge (cutoff Policy Rare limits scale debt_nn)
open CycleRetiming (changed Far)
open CycleInvoice (Slow)
variable {Q₀ x₂ y₃ : ℝ}
open Seeds (Test Accepted piece event weakSet mem_weak inside_mem)
open Restriction (Plan)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)
open FirstEquality (forget chords)
open CycleDates (Clear blank)
variable {T₁ : Set (X × Pins.Times n)} {S₁ : Finset (Ed a₀.q)}
    {J₂ J₃ : SimpleGraph H.verts} {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {u₃ : Test a₀} {u₄ : X} {R₁ : Set (State n × Times a₀.q)}
    {b₂ : ℕ} {l₂ : Selection.Codes a₀.q a₀.F}

variable (base : FullTest obs cal d M ε k (b+1) u₃)
    (sub : R₁ ⊆ forget a₀.q '' Seeds.part obs a₀ S₁ J₂ J₃ L u₃)
    (same : u₃.seat = Seat.zero a₀) (zero : Seeds.extra a₀ = 0)
    (loc : Placed B₁ a₀.q a₀.origin)
    (ll : Live obs cal d M ε k (b+1) a₀ u₃ u₄ v₁)
    (here : x ∈ a₀.J.verts) (there : y ∈ a₀.J.verts)
    (inA : s(x,y) ∈ a₀.J.edgeSet)
    (outside : s(x,y) ∈ chords a₀.q)
    (hit : Ask obs cal d M ε k (b+1) a₀ u₃ S₁ J₂ J₃ L P v₁)
variable (pol : Policy w θ v η τ) (upper : ∀ L, u₃.upper L = fee F a₀ (high n))
    (mr : MeasurableSet R₁)

def Hot (z : Entry obs cal ε η k a₀) :=
  CyclePair.charge F A a₀ obs.hn (obs.hc z.x) ≤ high n

def Takes (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε v η : ℝ) (k b : ℕ)
    (a₀ : Specification.Route w H) (o : Bool) (u : Test a₀) (p : Entry obs cal ε η k a₀ → Prop) :=
  ∀ z : Entry obs cal ε η k a₀, p z →
    Dates.Valid F.base A w (labels obs.hn (obs.hc z.x)) H b (CycleDates.request z) →
    (∀ t ∈ dates z d M b, (z.x,t) ∈ CycleDates.domain obs cal d M ε η k (b+1) a₀ o ∧
      Found z t) → u.Captures obs d M v k b z.x 1

include pay info caps full z pol in
theorem issue (o : Bool) :
    ∃ u : Test a₀, Issued obs M ε Z v C θ η k b (fixed F w A k η) {u} ∧
      Takes obs cal d M ε v η k b a₀ o u Hot := by
  have dm := known (a₀:=a₀) (obs:=obs) (cal:=cal) (ε:=ε) (d:=d) (M:=M)
    (η:=η) (k:=k) (b:=b+1) info.len o
  have dk := CycleDates.known (a₀:=a₀) (obs:=obs) (cal:=cal) (ε:=ε) (d:=d) (M:=M)
    (η:=η) (k:=k) (b:=b+1) info.len o
  have ok := eligible (mt:=dm)
    (CycleDates.eligible pay info z.co.proper (full.trans (Nat.le_succ _)) dk)
  let G := fun _ : Volume.Shell a₀.q => fee F a₀ (high n)
  have mg : ∀ L, Measurable (G L) := fun _ => bill ..
  let u := Admission.trial obs a₀ o dm (U:=G) mg
  refine ⟨u,issued pay info caps z (record pay ok mg) rfl pol (fun _ => rfl),?_⟩
  intro y h valid here
  have inc (p) (e : p ∈ dates y d M b) :
      (y.x,p) ∈ domain obs cal d M ε η k (b+1) a₀ o :=
    ⟨(here p e).1,y.st.lower pol.ep⟩
  refine ⟨CycleDates.request y,rfl,valid,?_⟩
  refine Seeds.ordinary (b:=b+1) (k:=k) (Λ:=Λ) (ε:=ε) (D:=D) (Z:=Z) (β:=β)
    (pay.survey.post y.x).1.toSchedule (fun t e => ⟨(y.x,t),inc t e,rfl⟩)
    (fun t e => (ok y.x t (inc t e)).real) ?_
  intro t ht L s y₀ r
  let p : Point obs cal d M ε v η k b a₀ := ⟨y,t,ht,(here t ht).2,L,s,y₀,r⟩
  have m : p.record ∈ CyclePair.ball F a₀ := by
    refine ⟨?_,trivial⟩
    change p.y.2 ∈ closedBall _ _
    rw [mem_closedBall_zero_iff,p.rel.root]
    exact VelocityPath.bounded (info.motions y.x).bd obs.hn _
      (CycleAlign.arrival pay info caps full p)
  change p.cost * 1 ≤ (CyclePair.ball F a₀).indicator (fun _ => high n)
    (read _ (Seeds.extend _ p.record))
  rw [mul_one,Seeds.read_extend,indicator_of_mem m]
  exact h

end
end CoulombR12.CycleCoarse
