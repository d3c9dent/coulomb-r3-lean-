import CoulombR12.CycleShield.Ring

/-! Use only bins that pay for the prescribed motion and the lower radius of the chord. -/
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

def EligibleBin (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) (Q : ℝ) (i : Grid n) :=
  Ok F w l Q i ∧ margin n ≤ px F w l i

def line (F : FlowData a σ) (ch : loose a₀ pair) (j : Ed a₀.q) (Φ : a₀.J.verts → Force σ) (D₀ : Set PhasePoint) (v η θ τ Q₁ : ℝ)
    (k : ℕ) (i : Grid n) (y : Space a₀) (s : ℝ) :=
  if EligibleBin F w (degree w k η) Q₁ i then
    ENNReal.ofReal (gap i) * allowance a₀ v θ τ *
      scan F ch j Φ D₀ 6 (gap i) (px F w (degree w k η) i) (qx F w (degree w k η) i) y s
  else 0

include g ch in
lemma line_m (i : Grid n) :
    Measurable (uncurry (line F ch j Φ D₀ v η θ τ Q₁ k i)) := by
  by_cases t : EligibleBin F w (degree w k η) Q₁ i
  · simp only [line,t,ite_true,uncurry_def]
    exact measurable_const.mul (scan_m F ch j Φ (g.setup.data _ t.1.1.1 t.1.1.2).m)
  simp only [line,t,ite_false,uncurry_def]
  exact measurable_const

include g ch z vp lim₁ in
lemma line_cost (i : Grid n) :
    (∫⁻ y, ∫⁻ s, line F ch j Φ D₀ v η θ τ Q₁ k i y s ∂volume
      ∂innerLaw (law w cal A v a₀ L j) (internal a₀)) ≤
      allowance a₀ v θ τ * ticket F w A 6 R Q₁ ξ η k n * ENNReal.ofReal Z₁ := by
  by_cases t : EligibleBin F w (degree w k η) Q₁ i
  swap
  · simp [line,t]
  let f := scan F ch j Φ D₀ 6 (gap i) (px F w (degree w k η) i) (qx F w (degree w k η) i)
  have fm : Measurable (uncurry f) := scan_m F ch j Φ (g.setup.data _ t.1.1.1 t.1.1.2).m
  have ms (y) : Measurable (f y) := fm.comp (measurable_const.prodMk measurable_id)
  simp only [line,ite_eq_left t]
  change (∫⁻ y, ∫⁻ s, ENNReal.ofReal (gap i) * allowance a₀ v θ τ * f y s ∂volume
      ∂innerLaw _ _) ≤ _
  simp_rw [lintegral_const_mul _ (ms _)]
  have l : Measurable fun y => ∫⁻ s, f y s := fm.lintegral_prod_right'
  rw [lintegral_const_mul _ l]
  refine (mul_le_mul' le_rfl (expected z g.setup ch t.1.1.1 t.1.1.2 t.1.2 vp t.2 lim₁)).trans_eq ?_
  rw [show ENNReal.ofReal (gap i) * allowance a₀ v θ τ * (ticket F w A 6 R Q₁ ξ η k n * ENNReal.ofReal (gap i)⁻¹ * ENNReal.ofReal Z₁) =
    (ENNReal.ofReal (gap i) * ENNReal.ofReal (gap i)⁻¹) *
      (allowance a₀ v θ τ * ticket F w A 6 R Q₁ ξ η k n * ENNReal.ofReal Z₁) from by ring,
    ←ENNReal.ofReal_mul t.1.1.1.le,mul_inv_cancel₀ t.1.1.1.ne',ENNReal.ofReal_one,one_mul]

end
end CoulombR12.CycleTariff
