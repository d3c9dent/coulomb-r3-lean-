import CoulombR12.Pruning.Reduce
import CoulombR3.Section3.CoordinatesOptions

/-! Record the R12 rates on a forest. Every batch carries the cycle and the actual interquartile inequality. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n g k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

def cost (B : VlasovBackground) (A : Settings) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (e : Sym2 H.verts) :=
  Graph.total B A (edge H hn hc e) P.t₁

def blk (w : Coordinates.Range) (B : VlasovBackground) (A : Settings)
    (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (i : ℕ) :=
  Pruning.pairs B A w i (labels hn hc) H

def price (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (k i : ℕ)
    (H : Full n) (F : SimpleGraph H.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Replay.Rates H.verts :=
  ⟨cost B A H hn hc,Pruning.low w i P.N,Pruning.high w i P.N,
    fun j e => ∃ E, Moments.Chord B A (Scales.lo w i j) H hn hc E e ∧ spine F E e ∧ E.card ≤ k⟩

lemma direct (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (k i : ℕ)
    (H : Full n) (F : SimpleGraph H.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    Export H.coe F id (cost B A H hn hc) (Moments.times B A H hn hc) P.N (Scales.lo w i) k
      (price w B A k i H F hn hc) := by
  refine ⟨by simp [price],?_⟩
  intro j e C m l h p s b
  simp only [Sym2.map_id]
  exact ⟨C,⟨m,l,h,fun f g a => (p _ g a).2,by rw [neg_mul]; exact s⟩,fun f g a => (p _ g a).1,b⟩

structure Generated (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (k i : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (c : Order H) : Prop where
  sound : c.Sound w
  pairs : c.R = blk w B A H hn hc i
  record : c.Written (price w B A k i H c.forest hn hc)

structure Assets (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (b₀ : ℝ)
    (k i : ℕ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  ts : Pruning.Tests w b₀ k
  slot : i ≤ w.g
  conn : H.Connected
  limits : Replay.Limits H.coe (blk w B A H hn hc i) (cost B A H hn hc) (Moments.times B A H hn hc)
    P.N w.δ' w.g k (Pruning.low w i P.N) (Pruning.high w i P.N) (Scales.lo w i) (Scales.hi w i)
  peak : Blocks.Peak H.coe (blk w B A H hn hc i) (cost B A H hn hc)
  force : ∀ e ∈ (blk w B A H hn hc i).edgeSet, P.N^w.p.nu < cost B A H hn hc e
  reduce : ∃ X : Pins.Graphs n, X.1.sub = H ∧ Pruning.Reduced B A w b₀ k i (labels hn hc) X

end
end CoulombR12.Ordering
