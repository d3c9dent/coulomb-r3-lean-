import CoulombR12.CycleAlign.Path

/-! Every nonspecified heavy omitted chord closes within the retained forest. -/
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

open Reduction Coordinates.Replay
open TreeVolume (OnPath)

lemma lift_cut (h : Coordinates.Range.Given H a₀.mode = some s(pair.1.val,pair.2.val)) :
    removed a₀ = some (side a₀ pair) := by
  obtain ⟨f,b,k⟩ := Option.map_eq_some_iff.mp h
  rw [Spread.removed,b,Option.map_some,Spread.onEdges_eq,k]
  rfl

lemma retained (ch : loose a₀ pair) (out : removed a₀ ≠ some (side a₀ pair))
    (w₁ : (n:ℝ)^Scales.maximum w < x₁.wt (side a₀ pair)) :
    a₀.q.order.forest.Reachable pair.1.val pair.2.val := by
  have s := x₁.z.co.res
  have z : x₁.paths.N = n := (obs.first x₁.z.x).setup.size
  have np : 1 ≤ x₁.paths.N := by
    rw [z]
    exact_mod_cast (le_trans (by decide : 1 ≤ 3) obs.hn)
  rw [←z] at w₁
  have o : s(pair.1.val,pair.2.val) ∈ a₀.q.order.π.omitted := by
    by_contra p
    exact ch.2 (s.sub.1 (deleteEdges_adj.mpr ⟨a₀.J.adj_sub ch.1,p⟩))
  have mem : s(pair.1.val,pair.2.val) ∈ covered a₀.q.order.moves := by
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp o with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · exact (out (lift_cut (by rw [← s.choice]; simpa using a))).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := FirstEquality.group_of_high book mem w₁
    (fun _ _ => Binned.available np)
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  exact (show a₀.q.order.forest.Adj i j from p _ m ne).reachable

lemma lost_small (ch : loose a₀ pair) (out : removed a₀ ≠ some (side a₀ pair))
    (m : OnPath a₀.tree pair.1.val pair.2.val j) (no : lost a₀.q j) :
    x₁.wt (side a₀ pair) ≤ (n:ℝ)^Scales.maximum w := by
  by_contra! v
  have h := retained x₁ ch out v
  let p := h.some
  have g : p.bypass.mapLe x₁.z.co.res.sub.1 = treePath _ a₀.tree pair.1.val pair.2.val :=
    eq_treePath_of_isPath _ a₀.tree (p.bypass_isPath.mapLe _)
  unfold OnPath at m
  rw [←g,Walk.edges_mapLe_eq_edges] at m
  exact no (p.bypass.edges_subset_edgeSet m)

end
end CoulombR12.CycleAlign
