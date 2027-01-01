import CoulombR12.Draws.Spans

/-! Borel readings of fixed deletion lists. -/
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

lemma fundsB (v : y₀.edges ⊆ Coordinates.edges H.coe) :
    Known fun x => funds (Ordering.price w F.base A k i H J₄ hn (c x)) b₁ y₀ := by
  have m (e) (u : e ∈ Coordinates.edges H.coe) :
      Measurable fun x => Ordering.cost F.base A H hn (c x) e :=
    s.total (fixed_edge hn c (embedded u))
  cases y₀ with
  | weak e => exact Known.le (m e (v (Finset.mem_singleton_self _))) (s.read.number.pow_const _)
  | ordinary e t => exact Known.le (m e (v (Finset.mem_singleton_self _))) (s.read.number.pow_const _)
  | group E => exact Known.each fun e _ => s.rateB _ _ _ _ e

lemma approveB (v : y₀.edges ⊆ Coordinates.edges H.coe) :
    Known fun x => Approve L₄ T₄ (Ordering.price w F.base A k i H J₄ hn (c x)) b₁ Z₀ y₀ := by
  let q x := Ordering.price w F.base A k i H J₄ hn (c x)
  apply Known.bits (fun x (_ : Unit) => funds (q x) b₁ y₀) (fun _ => s.fundsB v)
  intro x z t u
  refine ⟨?_,u.common⟩
  intro a L₄' b m
  have w : Check L₄' T₄ (q x) b₁ Z₀ y₀ := u.apply L₄' b m
  have j := t ()
  change Check L₄' T₄ (q z) b₁ Z₀ y₀
  cases y₀ with
  | weak => exact j.mp w
  | ordinary => exact ⟨j.mp w.1,w.2⟩
  | group => exact j.mp w

lemma manualB (v : covered l₁ ⊆ Coordinates.edges H.coe) :
    Known fun x => Manual L₄ T₄ (Ordering.price w F.base A k i H J₄ hn (c x)) Z₀ b₁ l₁ b₂ := by
  induction l₁ generalizing b₁ with
  | nil =>
    exact (Known.const (b₁ = b₂)).congr fun x =>
      ⟨fun e => by cases e; exact .nil _,fun m => by cases m; rfl⟩
  | cons y₀ l₁ ih =>
    have left : y₀.edges ⊆ Coordinates.edges H.coe := Finset.subset_union_left.trans v
    have right : covered l₁ ⊆ Coordinates.edges H.coe := Finset.subset_union_right.trans v
    have a := s.approveB (w:=w) (T₄:=T₄) (L₄:=L₄) (J₄:=J₄) (hn:=hn) (c:=c) (k:=k) (i:=i)
      (b₁:=b₁) (Z₀:=covered l₁ ∪ Z₀) left
    exact (a.both ((Known.const (Disjoint y₀.edges (covered l₁ ∪ Z₀))).both
      (ih (b₁:=b₁+1) right))).congr fun _ =>
      ⟨fun ⟨p,d,l₁⟩ => .cons p d l₁,fun m => by cases m with | cons a b c => exact ⟨a,b,c⟩⟩
end Book

end
end CoulombR12.Draws
