import CoulombR12.CyclePeak.Exceptional

/-! A measurable restriction recording physical weights and readings on every internal tree edge. -/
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

def Floor (F : FlowData a σ) (A : Graph.Settings) (a₀ : Specification.Route w H)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ j ∈ (graphOf a₀).edgeSet, (n:ℝ)^(-(4*w.α)) ≤
    Graph.sums F.base A (labels hn hc) P.t₁ j

def domain (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε η : ℝ) (k b : ℕ) (a₀ : Specification.Route w H)
    (o : Bool) :=
  CycleDates.domain obs cal d M ε η k b a₀ o ∩
    {z : X × Pins.Times n | Floor F A a₀ obs.hn (obs.hc z.1)}

theorem known (len : a = A.Tbar) (o : Bool) :
    MeasurableSet (domain obs cal d M ε η k b a₀ o) := by
  refine (CycleDates.known len o).inter ?_
  have h : Known fun x => Floor F A a₀ obs.hn (obs.hc x) := by
    refine Known.each fun i hi => ?_
    have m := CycleDates.inside (a₀:=a₀) (j₀:=i) ((Set.Finite.mem_toFinset _).mpr hi)
    exact Known.le measurable_const ((Draws.book obs len).total (fixed_edge obs.hn obs.hc m))
  exact h.comp measurable_fst

lemma eligible {mt : MeasurableSet (domain obs cal d M ε η k b₂ a₀ o)}
    {u : MeasurableSet (CycleDates.domain obs cal d M ε η k b₂ a₀ o)}
    (ok : Eligible obs cal d M ε k b₂ a₀ o u) :
    Eligible obs cal d M ε k b₂ a₀ o mt :=
  fun x t h => by
    obtain ⟨p,q,r,s,t₀,l,i,j⟩ := ok x t h.1
    exact ⟨p,q,r,s,t₀,l,i,j⟩

structure Live (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε : ℝ) (k b : ℕ) (a₀ : Specification.Route w H)
    (u : Test a₀) (x : X) (t : Times a₀.q) : Prop where
  acc : Accepted F w cal A Λ β d M ε D Z k b a₀ u obs.hn (obs.hc x) t
  off : Clear F A a₀ obs.hn (obs.hc x)
  floor : Floor F A a₀ obs.hn (obs.hc x)
  read : ∀ j : Ed a₀.q, j ∈ internal a₀ →
    Dates.Reading F.base A w (labels obs.hn (obs.hc x) (label a₀.q j))
      (blank a₀) d M (t j)

def FullTest (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (cal : Calibration F.base) (d M ε : ℝ) (k b : ℕ) (u : Test a₀) :=
  ∀ y p, (y,p) ∈ u.event → ∃ x : X, x.val = y ∧ Live obs cal d M ε k b a₀ u x (project a₀.q p)

lemma valid (t : FullTest obs cal d M ε k b₂ u₃) : u₃.Valid obs cal d M ε k b₂ := by
  intro y p h
  obtain ⟨x,r,a⟩ := t y p h
  exact ⟨x,r,a.acc⟩

end
end CoulombR12.CycleCoarse
