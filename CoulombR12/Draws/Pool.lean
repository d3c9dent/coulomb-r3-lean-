import CoulombR12.Draws.Laws

/-! The whole candidate pool and both hard graphs are Borel events at the stopping time. -/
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

lemma flags_meas (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0) (j : Sym2 (Fin n)) :
    Known fun x => j ∈ flags F.base A.ψ (labels hn (c x)) := by
  simp only [Graph.flags,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases l : j.IsDiag
  · simp only [l,not_true,false_and]; exact Known.const _
  exact (Known.const _).both (s.mark (fixed_label hn c l) A.ψ)

lemma price (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0)
    (D Z : ℝ) (H : Pins.Graphs n) :
    Measurable fun x => Graph.price F.base A D Z hn (labels hn (c x)) (P₀ x).t₁ H := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold Graph.price
  apply FirstEquality.weightB _ _ H (Real.rpow_pos_of_pos np _)
  · exact fun _ z => s.total (fixed_edge hn c z)
  · exact fun x _ _ => ((s.setup x).total_pos _ _ _ ⟨s.read.nn x,le_rfl⟩).le
  exact fun _ z i => (s.law (fixed_edge hn c z) _
    (Graph.bin_meas F.base.hT (by exact_mod_cast hn : 3 ≤ (n:ℝ)) i)).ennreal_toReal

lemma pool (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0)
    (w : Coordinates.Range) (ε D Z : ℝ) (I H : Full n) (l : ℕ → ℝ) :
    Known fun x => H ∈ Pins.underlying (Extraction.pool w F.base A ε D Z (P₀ x).t₁
      hn (labels hn (c x)) I l) :=
  FirstEquality.witnessB (fun x => flags F.base A.ψ (labels hn (c x)))
    (fun x => Graph.sums F.base A (labels hn (c x)) (P₀ x).t₁)
    (fun x => Graph.price F.base A D Z hn (labels hn (c x)) (P₀ x).t₁)
    (s.price hn c D Z) (s.flags_meas hn c)
    (fun _ z => s.total (fixed_label hn c (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ z)))
    w.K w.g w.R w.δ w.α ε D Z I H l

lemma gap (hn : 3 ≤ n) (c : ∀ x, (P₀ x).cls = fun _ => 0)
    (w : Coordinates.Range) (H : Full n) (i : ℕ) :
    Known fun x => Extraction.Gap F.base A w (labels hn (c x)) H i := by
  unfold Extraction.Gap
  refine Known.each fun j m => ?_
  have t := fixed_edge hn c m
  have v := s.height t
  exact (s.mark t _).imp ((Known.le v (s.read.number.pow_const _)).either
    (Known.lt (s.read.number.pow_const _) v))

lemma hard (H : Full n) (l : Primitive.Level) (J : SimpleGraph H.verts) :
    Known fun x => J = MixedPins.graph l σ A (P₀ x) H := by
  have p : Known fun x => ∀ y z : H.verts,
      J.Adj y z ↔ (MixedPins.graph l σ A (P₀ x) H).Adj y z := by
    apply Known.all
    intro y; apply Known.all; intro z
    refine (Known.const _).iff ?_
    by_cases v : y = z
    · subst y
      simp only [SimpleGraph.irrefl]; exact Known.const _
    have ne := Subtype.val_injective.ne v
    let c := fun x => (s.read.flow x).one
    have b := fixed_label (P:=P₀) s.read.hn c (j:=s(y.val,z.val)) (by simpa using ne)
    refine (Known.const (y ≠ z)).both ?_
    apply (Known.lt (s.read.number.pow_const l.threshold) (s.mass b)).congr
    intro x
    unfold Primitive.high
    exact iff_of_eq (congrArg (fun z => (P₀ x).N^l.threshold < z)
      (Graph.reads (s.setup x) (B:=F.base) (s.read.endT x) A s.read.hn (c x) _ _ ne).symm)
  exact p.congr fun _ => ⟨fun h => SimpleGraph.ext (funext fun i => funext fun j => propext (h i j)),fun h => by rw [h]; simp⟩

end Book

end
end CoulombR12.Draws
