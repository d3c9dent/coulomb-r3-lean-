import CoulombR12.Plain.Hit

/-! All hypotheses about chords, packing, fans and stamps follow from an actual witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Plain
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


open Reduction
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}
    {L : Volume.Shell q₀}
open SimpleGraph (Walk Adj isBridge_iff isAcyclic_iff_forall_adj_isBridge deleteEdges_adj)
open MixedPins (Placed)
open ForceTree (Chord ShortPath)

open TreeVolume (project)
open MixedPins (graph)
open Returns (Weights Threshold)
open CoulombR12.Comparison (monitor)
open Volume (Realizes paired tagged)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)}
    {c₀ d₁ D₁ C₀ L₀ : ℝ} {m₁ : ℕ} {S : Finset (Ed a₀.q)} {J₁ : Set PhasePoint}
    {v₀ : Times a₀.q} {τ : State n → ℝ} {Ω : State n → Ed a₀.q → Measure ℝ}
    {R : Set (State n × Times a₀.q)} {f : State n × Times a₀.q → ℝ≥0∞}
    {L₁ : Volume.Shell a₀.q}


variable (h : Hit F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃ hn hc t)
    (prep : Restriction.Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (loc : Placed B₁ a₀.q a₀.x) (bound : Ordering.Bounds w cal₀ A k K d n)
    (l : Room w A) (dp : d+Monitor.α₀/2 ≤ 1/10)

include h in
lemma Hit.plan : Restriction.Plan F A a₀.q .plain 0 a₀.F a₀.turn a₀.x ∅ S J₂
    (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  refine ⟨h.compat.proper,a₀.root,a₀.away,trivial,Finset.disjoint_empty_left _,
    fun _ _ _ => rfl,?_,measurable_const⟩
  rintro P hn hc _ ⟨_,_,t,rfl,z⟩
  refine ⟨?_,?_,z.time,z.full⟩
  · intro j r; rw [z.weak]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr r⟩)
  intro j m off
  rw [z.weak] at m
  exact (Finset.mem_filter.mp m).2.resolve_left off

include prep loc bound l dp in
lemma tests : Unmarked.Tests F S₀ w A Λ c₀ d₁ D₁ m₁ D Z a₀.turn B₁ J₃ (chords a₀.q)
    (Retiming.remaining B₁ (Anchors.marked a₀.turn a₀.F) (chords a₀.q))
    (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  rintro P hn hc _ ⟨_,_,t,rfl,u⟩
  obtain ⟨x,z,core⟩ := u.stop
  have v₁ := prep.ready.regular.data.lane _ a₀.slot u.sample.data (u.sample.tests _ a₀.slot)
  refine ⟨x,z,core,u.reduced,fun _ _ m => chord u.compat l u.cyclic loc bound v₁ m,?_⟩
  exact fun p eq _ _ m => ⟨d,short u.compat l u.cyclic loc bound v₁ prep.lim.length dp u.date p eq m⟩

include loc l in
lemma visible : Anchors.Visible F A a₀.turn B₁ a₀.F (chords a₀.q)
    (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  rintro P hn hc _ ⟨_,_,t,rfl,u⟩ x y m j f
  exact path u.compat u.sample.data l u.cyclic loc m j f

lemma fans : Unmarked.Enough F S₀ w A c₀ d₁ D₁ m₁ M₀
    (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  rintro P _ ⟨_,_,_,rfl,u⟩; exact u.fans

lemma bins : Stamped.Within F.base.T (Pins.variationCap Z (Pins.shifts w.g k b)) a₀.q
    (event F S₀ w cal₀ A Λ β d M ε D Z c₀ d₁ D₁ k b m₁ M₀ a₀ S J₂ J₃) := by
  rintro P _ ⟨_,_,_,rfl,u⟩ p; exact Stamped.exact_time a₀.span p _ u.date

lemma nontrivial (a₀ : Ticket w g H) (g₁ : g ≠ 0) : 1 ≤ B₁.G.edgeFinset.card := by
  have q := B₁.tree.card_edgeFinset
  by_contra! k₀
  have u := a₀.tree.card_edgeFinset
  have h₁ : Fintype.card H.verts ≤ 1 := by omega
  let y : Subsingleton H.verts := Fintype.card_le_one_iff_subsingleton.mp h₁
  have z : H.coe = ⊥ := by
    ext x v
    exact iff_of_false (fun h => h.ne (Subsingleton.elim _ _)) (by simp)
  have t : (chords a₀.q).card = 0 := by simp [FirstEquality.chords,z]
  rw [FirstEquality.card_chords] at t
  have c := a₀.fixed
  have e : Fintype.card (Ed a₀.q) = 0 := by
    have p : a₀.q.tree.edgeFinset.card = Fintype.card (Ed a₀.q) := by
      simp [Ed,SimpleGraph.edgeFinset]
    omega
  have v : taxCount a₀.F a₀.q ∅ id ≤ Fintype.card (Ed a₀.q) := Finset.card_le_univ _
  unfold rank at c
  omega

end
end CoulombR12.Plain
