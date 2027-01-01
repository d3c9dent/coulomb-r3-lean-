import CoulombR12.Plain.Tree

/-! The retained marks and the independent chords account for exactly the selected rank. -/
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

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


lemma flag {e : Sym2 (Fin n)} (m : e ∈ H.edgeSet) :
    e ∈ flags B A.ψ (labels hn hc) ↔ Marks.marked B A.ψ (labels hn hc e) := by
  have l := SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ (H.edgeSet_subset m)
  simp [flags,l]

lemma rank_eq (v₁ : Moments.Lane cal A w Λ d M i P)
    (bound : Ordering.Bounds w cal A k K d n)
    (res : Ordering.Result w B A k i hn hc .plain q₀)
    (f : ∀ e ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc e) ↔ e ∈ U) :
    Pins.rankH (flags B A.ψ (labels hn hc)) H = rank q₀ U ∧
    rank q₀ U = (chords q₀).card + (Anchors.marks q₀ U).card := by
  have permit : Ordering.Permit w B A 0 k hn hc (.plain (H:=H)) := trivial
  have t : ∀ e ∈ H.edgeSet, e ∈ flags B A.ψ (labels hn hc) → e ∈ retained H q₀.tree := by
    intro e m h
    obtain ⟨j,hj,_,z⟩ := Ordering.all_marks v₁ bound res permit m ((flag m).mp h)
    exact Finset.mem_image.mpr ⟨j,SimpleGraph.mem_edgeFinset.mpr z,hj⟩
  have a : taxCount U q₀ ∅ id = (Anchors.marks q₀ U).card := by
    unfold taxCount Anchors.marks
    congr 1
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,discounted,id_eq,
      Set.notMem_empty,not_false_eq_true,and_true]
    refine ⟨And.right,fun m => ⟨not_not.mpr ?_,m⟩⟩
    exact (Ordering.survives v₁ bound res permit (edgeSet_mono res.sub.2 e.2)
      ((f _ (mem_label res.sub.2 e)).mpr m)).1
  rw [FirstEquality.tax_split res.sub.2 res.tree _ t,rank,a,FirstEquality.card_chords]
  refine ⟨?_,rfl⟩
  congr 2
  ext e
  simp only [Anchors.marks,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (flag (mem_label res.sub.2 e)).trans (f _ (mem_label res.sub.2 e))

structure Compatible (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (a₀ : Ticket w g H) : Prop where
  res : Ordering.Result w B A k a₀.i hn hc .plain a₀.q
  proper : Proper a₀.q.order
  dist : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ a₀.F
  main : ∀ e ∈ a₀.q.order.forest.edgeSet, e ∉ a₀.q.order.R.edgeSet →
    (Moments.matched B A (Scales.params w a₀.i) (edge H hn hc e) ↔ e ∈ a₀.S)
  split : g = (chords a₀.q).card + (Anchors.marks a₀.q a₀.F).card

theorem ticket (a : Ordering.Assets w B A β k i H hn hc)
    (v₁ : Moments.Lane cal A w Λ d M i P) (bound : Ordering.Bounds w cal A k K d n)
    (eq : Pins.rankH (flags B A.ψ (labels hn hc)) H = g) (small : g < w.g) :
    ∃ a₀ : Ticket w g H, a₀.i = i ∧ Compatible w B A k hn hc a₀ := by
  obtain ⟨q,s,h,low⟩ := choose a
  let U := H.edgeSet ∩ (flags B A.ψ (labels hn hc) : Set _)
  let Y := {e ∈ H.coe.edgeSet | Moments.matched B A (Scales.params w i) (edge H hn hc e)}
  have f : ∀ j ∈ H.edgeSet, Marks.marked B A.ψ (labels hn hc j) ↔ j ∈ U :=
    fun _ m => ⟨fun u => ⟨m,(flag m).mpr u⟩,fun u => (flag m).mp u.2⟩
  obtain ⟨e,e'⟩ := rank_eq v₁ bound s f
  obtain ⟨x⟩ := s.tree.connected.nonempty
  have u := s.gen.sound.assign
  refine ⟨⟨q,i,q.order.z x,U,Y,s.gen.sound,s.nd,s.eq,s.choice,s.info,s.sub.1,s.sub.2,s.tree,
    (u.2 x _ (u.1 x)).symm,low,v₁.index,inter_subset_left,fun _ y => y.1,
    e.symm.trans eq,small⟩,rfl,s,h,f,?_,eq.symm.trans (e.trans e')⟩
  exact fun _ h _ => ⟨fun m => ⟨edgeSet_mono s.sub.2 (edgeSet_mono s.sub.1 h),m⟩,And.right⟩

end
end CoulombR12.Plain
