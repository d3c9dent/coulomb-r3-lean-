import CoulombR12.Ordering.Plain

/-! Adapted from ATG CoordinatesSeedInfo for R12 weights, matching, and rejection rules. -/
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

structure SeedInfo (w : Coordinates.Range) (B : VlasovBackground) (A : Settings) (b₀ : ℝ) (k : ℕ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (J : H.coe.Subgraph)
    (p : Option (Sym2 J.verts)) : Prop where
  done : ∃ I : Full n, ∃ η : ℝ, η ≤ w.p.nu ∧ Ended P.N η w.α b₀
    (sums B A (labels hn hc) P.t₁) w.g k I (J.map H.hom)
  present : ∀ e ∈ H.edgeSet, e ∉ (J.map H.hom).edgeSet → ¬ H.spanningCoe.IsBridge e →
    P.N^(-(4*w.α)) ≤ sums B A (labels hn hc) P.t₁ e
  ask : ∀ e, p = some e → e ∈ cyclic J.coe ∧
    ¬marked B A.ψ (edge H hn hc (embedEdge J e)) ∧
    (∀ j ∈ (J.map H.hom).edgeSet, Marks.marked B A.ψ (labels hn hc j) →
      cost B A H hn hc (embedEdge J e) ≤ 1)

variable (a₁ : Assets w B A b₀ k i H hn hc) (s : SeedInfo w B A b₀ k hn hc J p)
include a₁ s

lemma seed_result (o : J.verts) :
    SeedResult H.coe J o (blk w B A H hn hc i) (cost B A H hn hc) (Pruning.low w i P.N) (Pruning.high w i P.N)
      (Scales.lo w i) (Moments.times B A H hn hc) P.N w.g p := by
  obtain ⟨Z,rfl,_,_,t⟩ := a₁.reduce
  obtain ⟨I,η,u,r⟩ := s.done
  exact t I J η u r (fun e m => s.present e m.1 m.2.1 m.2.2) o p (fun e eq => ⟨(s.ask e eq).1,(s.ask e eq).2.1⟩)

theorem seed_end (F : SimpleGraph H.verts) :
    ∃ η, EndData J (blk w B A H hn hc i) (cost B A H hn hc) (Moments.times B A H hn hc)
      P.N w.δ' η w.α b₀ w.g k (price w B A k i H F hn hc) (Scales.lo w i) (Scales.hi w i) := by
  obtain ⟨I,η,u,r⟩ := s.done
  exact ⟨η,a₁.limits,w.ha,transfer_seed J w.ha r,fun e h =>
    (Real.rpow_le_rpow_of_exponent_le a₁.limits.hn.le u).trans_lt (a₁.force e h),
    fun j hj => ⟨(Scales.bounds w i j).2.2.1,(a₁.ts.floor i a₁.slot j (Pruning.valid w hj)).2,rfl⟩⟩

omit a₁ in
lemma SeedInfo.pr : ∀ e, p = some e → e ∈ J.coe.edgeSet :=
  fun e r => (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp (s.ask e r).1).1

end
end CoulombR12.Ordering
