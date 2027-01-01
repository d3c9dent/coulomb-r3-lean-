import CoulombR12.Ranks.Estimate
import CoulombR12.Ordering.Marked

/-! An acyclic input needs no bridge and uses the empty deletion plan. -/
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

open FirstEquality (directBranch)
open SimpleGraph

lemma direct_sound (s : Ordering.Result w B A k i hn hc .plain q₀) (t : H.coe.IsTree) (x : H.verts) :
    Ordering.Result w B A k i hn hc .plain (directBranch q₀ x) ∧ bridges (directBranch q₀ x) = 0 := by
  let q' := directBranch q₀ x
  have ac : q'.order.forest = H.coe := by
    simp [Order.forest,Plan.tree,q',directBranch,Plan.omitted,Plan.core]
  have a : q'.order.Sound w := by
    refine Order.sound (X:=[]) w q'.order t.isAcyclic
      ⟨fun y => t.connected y x,fun _ _ _ => rfl⟩
      (s.gen.sound.sub.trans (s.sub.1.trans s.sub.2)) s.gen.sound.mt ?_ rfl
      (by simp) (Nat.zero_le _) (Nat.zero_le _) (by simp [q',directBranch])
    simp
  refine ⟨⟨⟨a,s.gen.pairs,⟨.nil 0,.nil 0⟩⟩,rfl,.nil,rfl,t,rfl⟩,?_⟩
  change bridges q' = 0
  have e : ∀ j : Ed q', ¬ lost q' j := by
    intro j; unfold lost; rw [ac]; exact not_not.mpr j.2
  simp [bridges,e]

theorem choose (a : Ordering.Assets w B A β k i H hn hc) :
    ∃ q : Branch H, Ordering.Result w B A k i hn hc .plain q ∧ Proper q.order ∧
      (H.coe.IsTree → bridges q = 0) := by
  obtain ⟨q,g,h⟩ := Successive.choose a .plain trivial
  by_cases e : H.coe.IsTree
  · obtain ⟨x⟩ := g.tree.connected.nonempty
    obtain ⟨l,m⟩ := direct_sound g e x
    exact ⟨_,l,fun _ _ t => by simp [directBranch,Order.moves] at t,fun _ => m⟩
  exact ⟨q,g,h,fun y => (e y).elim⟩

end
end CoulombR12.Plain
