import CoulombR12.CycleShift.Span
import CoulombR12.CycleActual.True

/-! Local inversion at an actual tree edge gives the relative phase discrepancy. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleAlign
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

abbrev start (x₁ : Point obs cal d M ε v η k b a₀) := seeds (chart a₀) F (snap x₁)
abbrev dev (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts) (t : ℝ) :=
  sep F x₁.paths (code a₀ y) (start x₁ y) t

lemma positions (y : a₀.J.verts) (h : 0 < (twig a₀.q a₀.J).dist a₀.entry y) :
    ∃ j : Core a₀.q a₀.J, ((chart a₀).index j).val = y ∧
      a₀.turn.child j.val = y.val ∧
      a₀.turn.father j.val = (treeParent _ a₀.twigs a₀.entry y h).val := by
  have ne : y ≠ a₀.entry := fun e => by rw [e,dist_self] at h; omega
  let b : Down a₀.origin := ⟨y.val,fun m => ne (Subtype.ext m)⟩
  have e := a₀.away.endpoints a₀.tree b
  exact ⟨(place a₀).symm ⟨y,ne⟩,congrArg Subtype.val ((place a₀).apply_symm_apply _),
    e.1,e.2.trans (twig_parent a₀.tree a₀.twigs a₀.entry y h _).symm⟩

lemma diff (y : a₀.J.verts) (h : 0 < (twig a₀.q a₀.J).dist a₀.entry y)
    (i : ((chart a₀).index j₁).val = y)
    (e : a₀.turn.child j₁.val = y.val)
    (f : a₀.turn.father j₁.val = (treeParent _ a₀.twigs a₀.entry y h).val) :
    dev x₁ y (project a₀.q x₁.p j₁.val) -
      dev x₁ (treeParent _ a₀.twigs a₀.entry y h) (project a₀.q x₁.p j₁.val) =
        x₁.y.1 j₁.val - truth a₀.turn (project a₀.q x₁.p) x₁.paths j₁.val := by
  have r := CycleMotion.at_index (chart a₀) F (fun _ => 0) (fun i => ((snap x₁).1 i).1)
    (start x₁) j₁
  have s := CycleMotion.observe (chart a₀) F (fun _ => 0) (snap x₁)
  change CycleMotion.readout _ _ _ _ (start x₁) = _ at s
  rw [s,i] at r
  change x₁.y.1 j₁.val =
    coast F (project a₀.q x₁.p j₁.val) (start x₁ y) -
    coast F (project a₀.q x₁.p j₁.val) (start x₁ (stem a₀.twigs a₀.entry a₀.entry y)) at r
  rw [Spread.first_stem h] at r
  unfold dev CycleShift.sep
  rw [sub_sub_sub_comm,←r,truth,e,f,actual,actual,←TreeVolume.Kick.cast_sub]
  rfl

end
end CoulombR12.CycleAlign
