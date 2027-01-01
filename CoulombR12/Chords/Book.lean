import CoulombR12.Restriction.Cancel
import CoulombR3.Section3.PlainBook

/-! Heavy omitted edges outside the designated part are certified by their synchronized paths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}

lemma available (slot : i ≤ w.g) (np : 1 ≤ P.N)
    (l : j < w.J) :
    Pruning.low w i P.N j ≤ P.N^w.ζ ∧ Pruning.high w i P.N j ≤ P.N^w.ζ := by
  obtain ⟨_,_,_,_,t⟩ := Scales.tests w
  obtain ⟨a,_,_,_,b,_⟩ := t i slot j l
  exact ⟨Real.rpow_le_rpow_of_exponent_le np (by linarith only [w.hz,w.p.hlam_pos,a]),
    Real.rpow_le_rpow_of_exponent_le np (by linarith only [w.hz,w.p.hlam_pos,b])⟩

theorem high_edges (slot : i ≤ w.g) (np : 1 ≤ P.N)
    (s : Result w B A k i hn hc m q₀) (sub : q₀.tree ≤ G)
    (pres : ∀ e, Given H m = some e → e ∈ G.edgeSet) :
    FirstEquality.High H.coe G (Graph.sums B A (labels hn hc) P.t₁ ∘ embedEdge H) (P.N^w.ζ) := by
  intro x l u v h b no
  have out : s(u,v) ∈ q₀.order.π.omitted := by
    by_contra z
    exact no (sub (s.sub.1 (deleteEdges_adj.mpr ⟨h,z⟩)))
  have mem : s(u,v) ∈ covered q₀.order.moves := by
    rw [Coordinates.Range.Order.moves,covered_append]
    rcases Finset.mem_union.mp out with a|a
    · exact Finset.mem_union_left _ a
    rcases Finset.mem_union.mp a with a|a
    · exact (no (pres s(u,v) (by rw [← s.choice]; simpa using a))).elim
    exact Finset.mem_union_right _ a
  have book := s.gen.record.full.book rfl s.gen.sound.blank.rooted
  obtain ⟨j,E,t,p,_⟩ := FirstEquality.group_of_high book mem (l.trans b)
    (fun j h => available slot np (h.trans_le s.gen.sound.drop.len))
  apply Coordinates.around t.loop t.mem
  intro i j m ne
  have d : G.Adj i j := sub (edgeSet_mono s.sub.1 (p _ m ne))
  exact (show (above G (Graph.sums B A (labels hn hc) P.t₁ ∘ embedEdge H) x).Adj i j from
    ⟨d,b.trans_le (t.least _ m ne)⟩).reachable

end
end CoulombR12.Chords
