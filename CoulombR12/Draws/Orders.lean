import CoulombR12.Draws.Manual

/-! Measurability of the pair forest and of the two ordered lists of deletions. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Draws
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

variable {η v C Y : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}

open TreeVolume (project)
open FirstEquality (forget project_core project_meas)
open Chords (clock)
open scoped CoulombR12.Volume
variable {E : Set (State n × Pins.Times n)} {R : Set (State n × Times q₀)}
    {z₁ : State n} {V : Set (Pins.Times n)}


open FirstEquality (Paths Fixed Known fixed_edge fixed_label)
open Passages.Angles (centre impact duration angle)
open Passages.Individual (signal magnitude Isolated)
variable {X Y₁ : Type} [MeasurableSpace X] [MeasurableSpace Y₁]
    {P₀ : X → GroupSystem n} {e : (x : X) → LocalEdge (P₀ x)}
    {c₁ : ∀ x, (P₀ x).cls = fun _ => 0} {t₀ u₀ : X → ℝ}

open FirstEquality (clampAt clamp_mem clamp_on)
namespace Book
variable (s : Book F A P₀)
include s
open PinMoment (loop_in)
open Coordinates.Range (Given)
open FirstEquality.Surveyed (funds)
variable {c : ∀ x, (P₀ x).cls = fun _ => 0}
    {J₄ T₄ : SimpleGraph H.verts} {E₀ Z₀ : Finset (Sym2 H.verts)}
    {b₁ b₂ : ℕ} {l₁ : List (Move H.verts)} {y₀ : Move H.verts} {L₄ : Layout H.verts}
    {j' : Sym2 H.verts}

lemma pairsB (J₄ : SimpleGraph H.verts) (i : ℕ) :
    Known fun x => J₄ = Ordering.blk w F.base A H hn (c x) i := by
  have u (v y : H.verts) : Known fun x =>
      s(v,y) ∈ (Ordering.blk w F.base A H hn (c x) i).edgeSet := by
    simp only [Ordering.blk,Pruning.mem_pairs]
    by_cases m : s(v,y) ∈ H.coe.edgeSet
    · exact (Known.const _).both (s.block (fixed_edge hn c (embedded (edges_iff.mpr m))) w i)
    simp only [m,false_and]; exact Known.const _
  exact (Known.all fun v => Known.all fun y =>
    (Known.const (J₄.Adj v y)).iff (u v y)).congr fun _ =>
      ⟨fun l => SimpleGraph.ext (funext fun v => funext fun y => propext (l v y)),
        fun e => by rw [e]; simp⟩

lemma generatedB (o : Coordinates.Range.Order H) (z : o.Sound w) (k i : ℕ) :
    Known fun x => Ordering.Generated w F.base A k i hn (c x) o := by
  let q x := Ordering.price w F.base A k i H o.forest hn (c x)
  have t : Known fun x => o.Written (q x) := by
    have v := s.manualB (w:=w) (L₄:=o.blank) (T₄:=o.R) (J₄:=o.forest) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=0) (b₂:=o.π.outside.length) (Z₀:=o.π.core) (o.π.left.trans z.drop.sub)
    have w := s.manualB (w:=w) (L₄:=o.blank) (T₄:=o.R) (J₄:=o.forest) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=o.π.outside.length) (b₂:=o.π.count) (Z₀:=∅) (o.π.right.trans z.drop.sub)
    exact (v.both w).congr fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.outer,a.inner⟩⟩
  exact ((s.pairsB (w:=w) (hn:=hn) (c:=c) o.R i).both t).congr fun _ =>
    ⟨fun a => ⟨z,a.1,a.2⟩,fun a => ⟨a.pairs,a.record⟩⟩

lemma resultB (q : Branch H) (z : q.order.Sound w) (k i : ℕ) (m : Coordinates.Range.Mode H)
    (ok : Known fun x => Ordering.Honors F.base A hn (c x) q m) :
    Known fun x => Ordering.Result w F.base A k i hn (c x) m q := by
  have u₀ := Known.const (X:=X) (q.order.π.middle = Given H m ∧ q.deleted.Nodup ∧
    q.order.π.omitted = q.deleted.toFinset ∧ q.tree.IsTree)
  exact ((s.generatedB (hn:=hn) (c:=c) _ z k i).both (u₀.both ok)).congr fun _ =>
    ⟨fun ⟨g,⟨u,v,w,t⟩,i⟩ => ⟨g,u,v,w,t,i⟩,
      fun a => ⟨a.gen,⟨a.choice,a.nd,a.eq,a.tree⟩,a.info⟩⟩

lemma matchesB (m : j' ∈ H.coe.edgeSet) (p : LocalTestParams) :
    Known fun x => Moments.matched F.base A p (edge H hn (c x) j') := by
  have v := fixed_edge hn c (embedded (edges_iff.mpr m))
  exact (s.isolated v A.ε).both (Known.le (s.read.number.pow_const _) (s.theta v))

end Book

end
end CoulombR12.Draws
