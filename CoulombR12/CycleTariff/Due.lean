import CoulombR12.CycleTariff.Tally

/-! Absorb the exceptional force, the charge of its pin, and the change of root together. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTariff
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
open ExtraCost (Flag pointOf)
open SignedFlight (Side)
open OtherLarge (Meets tip foot)
open VelocityTest (name)
open PeakTree (Index level)
variable (ok₀ : MidTree.Conditions F S w cal A M τ n)
    (rule : Law σ n δ τ)
open CycleHeavy (heavyEdge cutoffQ boundQ Band)
open CycleMixture (pick)
open CycleBranch (stand)
open CycleBase (SeatBill)
open CycleGather (shift payback)
variable {Ξ : RoughPin → Space a₀ → ℝ → ℝ≥0∞} {U₀ : Set RoughPin}
  (off₁ : ¬ On a₀ pair i₇)
  (bd : CutWindow.Budget F w A n τ)
  (op₁ : overhead A v ≤ 100*μ₁)
open CycleFloor (valid thick)
open CycleHeavy (forces)
open Returns (Force)
variable {B₂ Z₁ : ℝ} {r₄ : Flag} {m₃ : ℕ} {Φ : a₀.J.verts → Force σ}
open CycleBins (gap xbin vbin px qx Ok le_one tiny held locate)
open CycleShield (margin enlargement toll scan scan_m expected skips)
variable {i₃ : Grid n} (vp : 0 ≤ v)
    (lim₁ : CycleForced.Limit (fun i : (ring ch).rim => Φ i) (margin n) Y Z₁)

def raise (θ δ : ℝ) := θ + (4*δ/5+200*μ₁)/10

include op₁ in
lemma settle (np : 0 < (n:ℝ)) (nn : 1 ≤ (n:ℝ)) (tp : 0 < τ) :
    power n (overhead A v) *
      (power n (-3*τ) * Seeds.target (raise θ δ) v a₀ * ENNReal.ofReal (toll n δ) * power n τ) ≤
      1 * Seeds.target θ v a₀ := by
  rw [one_mul]
  unfold Seeds.target
  rw [show ENNReal.ofReal (toll n δ) = power n (4*δ/5) from rfl,
    ←power_plus np,←power_plus np,←power_plus np,←power_plus np]
  apply power_le nn
  unfold raise
  linarith only [op₁,tp,CycleSparse.scales.1]

include z info ok₀ in
lemma coordinate (L : Volume.Shell a₀.q) :
    laws w cal A v L a₀.F i₇.val univ ≤ power n τ := by
  have h := CycleBranch.off z _ i₇.property
  rw [Volume.price_eq _ _ _ _ _ _ _ h.2,ite_eq_right h.1,one_smul]
  refine (info.ready.fees.control _ info.lim.vp info.ready.hi _).mass.trans
    (ENNReal.ofReal_le_ofReal ?_)
  have nn : 0 ≤ (n:ℝ)^τ := by positivity
  linarith only [ok₀.mass,nn]

def table (F : FlowData a σ) (ch : loose a₀ pair) (rule : Law σ n δ τ)
    (i : internal a₀) (r : Flag) (D₀ : Set PhasePoint) (v η θ Q₁ : ℝ) (k : ℕ) (q : RoughPin) :=
  tally F ch i.val (forces rule a₀ i r (OtherLarge.index rule r q)) D₀ v η (raise θ δ) τ Q₁ k

include ch rule g in
lemma table_m (r : Flag) :
    Measurable (fun t : RoughPin × (Space a₀ × ℝ) =>
      table F ch rule i₇ r D₀ v η θ Q₁ k t.1 t.2.1 t.2.2) := by
  unfold table
  exact CycleMixture.discrete (OtherLarge.index_known rule r)
    (f:=fun m => tally F ch i₇.val (forces rule a₀ i₇ r m) D₀ v η (raise θ δ) τ Q₁ k)
    (fun _ => tally_m ch g)

end
end CoulombR12.CycleTariff
