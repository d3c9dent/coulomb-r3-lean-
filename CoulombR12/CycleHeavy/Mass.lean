import CoulombR12.CycleGather.Cover
import CoulombR12.PairCost.Theorem

/-! The single heavy edge is retained without rounding. Its time and phase obey the physical pin bounds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleHeavy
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
    {u₃ : X}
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
open CycleBranch (base atPin density gain law)
open CycleRotate (turn init)
variable (rim : root ∈ CycleTrim.path (chart a₀) pair.1 pair.2)
    (away : (chart a₀).edge (h.idx u₂) ∉ ringOf a₀.twigs s(pair.1,pair.2))
    (setup : CycleSeat.Setup F w A G₀ R Q₁ ξ v D₀ n)
open ChordFlight (depth)
open CycleNested (locus)
open CycleBranch (premium)
open CycleRelocate (Settles cut)
variable {other : a₀.J.verts × a₀.J.verts} {i₇ : internal a₀}
    (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (ovh : overhead A v ≤ Initial.ud/2)
open CycleExtra (Extra Outside Wide On width₀ width₁ rimAt)
open CycleChoice (Hidden)
open TreeVolume (pre)
open TwinTree (own exactPhase)
open FixedForce (Strong Regime Law)
open CycleLarge (mass named)
open LocalEdge (initialScale)
open CycleSparse (pooled)
variable (he : CycleSparse.High x₁ (label a₀.q i₇.val))
    (core : PeakTree.Core F S w cal A M τ n)
    (sm : OtherLarge.Small F.base w A τ n)

abbrev heavyEdge (x : Point obs cal d M ε v η k b a₀) (i : internal a₀) :=
  leg x (label a₀.q i.val)

abbrev whenAt (x : Point obs cal d M ε v η k b a₀) (i : internal a₀) :=
  project a₀.q x.p i.val

include caps ep in
lemma weight (m : f₁ ∈ (graphOf a₀).edgeSet) :
    x₁.wt f₁ = Marks.weight (leg x₁ f₁) σ A.Tbar A.A :=
  mass caps ep x₁ m

include pay info caps full pol he in
lemma forest : ¬ lost a₀.q i₇.val := by
  obtain ⟨o,m⟩ := pooled pay info caps full x₁ (CycleSparse.High.mask caps x₁ pol he)
  have a := CycleSparse.accept pay info full x₁.z.co.proper _ _ m
  intro h
  have t := obs.first x₁.z.x
  have q := a.real.small a₀.turn i₇.val h
  have u : bulkWeight x₁.paths σ A.A (a₀.turn.child i₇.val) (a₀.turn.father i₇.val) =
      Graph.values F.base A (labels obs.hn (obs.hc x₁.z.x)) (label a₀.q i₇.val) := by
    rw [label,a₀.turn.names]
    exact Graph.reads t.setup.toSetup (B:=F.base) t.first.mem.2 A obs.hn (obs.hc x₁.z.x) _ _
      (a₀.turn.ne _)
  rw [t.setup.size] at q
  have g : Scales.maximum w < At x₁ (label a₀.q i₇.val) := by
    linarith only [he.big,(limits pol).1,scale.1,scale.2.1,CycleSparse.scales.2.1]
  have p := Real.rpow_lt_rpow_of_exponent_lt (big obs.hn) g
  rw [eq_at,weight caps pol.ep x₁ (CycleSparse.High.member x₁ he)] at p
  exact p.not_ge (u.symm.le.trans q)

lemma stored (h : ¬ lost a₀.q i₇.val) :
    (pre (x₁.record.2 i₇)).2 =
      history x₁.paths (pin (whenAt x₁ i₇)) (a₀.turn.child i₇.val).val -
      history x₁.paths (pin (whenAt x₁ i₇)) (a₀.turn.father i₇.val).val := by
  have out := (CycleBranch.off x₁.z i₇.val i₇.property).2
  change (pre (whenAt x₁ i₇,x₁.y.1 i₇.val)).2 = _
  rw [x₁.rel.kept i₇.val (not_not.mp h),datum,ite_eq_right (fun h => out h.1),truth,
    Restoration.segment,whenAt,TreeVolume.pre_cast]

include pay pol he core sm in
lemma isolated : Isolated F.base (heavyEdge x₁ i₇) A.ε := by
  refine CycleLarge.isolated pay x₁ pol core.bills sm (CycleSparse.High.member x₁ he)
    (fun i m d => (he.tiny i m d).trans_le ?_)
  exact Real.rpow_le_rpow_of_exponent_le (CycleGuide.n1 (obs:=obs)) (by linarith [scale.1,scale.2.1])

include pay info pol he core sm in
lemma physical :
    LowTree.Pin F S w cal A Λ d M τ (heavyEdge x₁ i₇).initialScale (heavyEdge x₁ i₇)
      (own (heavyEdge x₁ i₇) (whenAt x₁ i₇)) := by
  let f := heavyEdge x₁ i₇
  have a := pay.opt.prep
  have sample := Admission.sample a.term a.delta (fun x => (pay.survey.post x).1) x₁.z.ok
  have c := core.bills (obs.first x₁.z.x) (obs.good x₁.z.x).start a.delta a.term
  have t := CycleActual.reading pay x₁ (CycleSparse.High.member x₁ he)
  have l := info.ready.bounds sample _ _ f.property.2.2 _
    (show pin (whenAt x₁ i₇) ∈ Icc 0 x₁.paths.t₁ from
      ⟨le_max_right ..,max_le t.time.2 (obs.first x₁.z.x).pos.le⟩)
  have gp := sample.data.setup.pos f
  refine ⟨sample.data,Restore.actual sample,c,(fun i => by rw [obs.initial];exact (info.init _ _).2),
    isolated pay x₁ pol he core sm,gp,⟨le_rfl,by linarith⟩,t.time,t.point,l,rfl,?_⟩
  simp only [own,TreeVolume.pre_cast,exactPhase]

end
end CoulombR12.CycleHeavy
