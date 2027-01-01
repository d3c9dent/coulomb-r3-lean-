import CoulombR12.Successive.Tree

/-! Cuts before marked parents and after weak edges in the rooted order. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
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

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child a₁ a₂ : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

def opened (G : SimpleGraph H.verts) (root : H.verts) (tags weak : Set (Sym2 H.verts)) :=
  {y | (∃ z, Down G root y z ∧ s(y,z) ∈ tags) ∨
    (∃ x, Down G root x y ∧ s(x,y) ∈ weak)}

def left (G : SimpleGraph H.verts) (root : H.verts) (tags weak : Set (Sym2 H.verts)) :=
  part G root (opened G root tags weak)

structure Priority (G : SimpleGraph H.verts) (root parent child : H.verts)
    (tags weak : Set (Sym2 H.verts)) : Prop where
  tree : G.IsTree
  sub : G ≤ H.coe
  step : Down G root parent child
  away : parent ≠ root
  now : s(parent,child) ∈ tags
  rank : ∀ x y, Down G root x y → s(x,y) ∈ tags ∪ weak → G.dist root parent ≤ G.dist root x

namespace Priority
variable (s₀ : Priority G root parent child tags weak)
include s₀

lemma low (y : H.verts) (m : y ∈ opened G root tags weak) : G.dist root parent ≤ G.dist root y := by
  rcases m with ⟨z,a,b⟩|⟨x,a,b⟩
  · exact s₀.rank _ _ a (.inl b)
  exact (s₀.rank _ _ a (.inr b)).trans a.2.le

lemma out (h : Down G root x y) (a : s(x,y) ∈ tags ∪ weak) :
    y ∉ left G root tags weak := by
  intro i
  obtain ⟨u,q⟩ := above s₀.tree h i
  rcases a with t|t
  · have ne : x ≠ root := by
      intro e
      obtain ⟨z,w⟩ := prior s₀.tree s₀.away
      have r := (w.2.trans_le (s₀.rank _ _ h (.inl t)))
      rw [e,dist_self] at r
      omega
    obtain ⟨z,w⟩ := prior s₀.tree ne
    exact (above s₀.tree w u).2 (.inl ⟨y,h,t⟩)
  exact q (.inr ⟨x,h,t⟩)

lemma untouched (i : x ∈ left G root tags weak) (j : y ∈ left G root tags weak)
    (a : G.Adj x y) : s(x,y) ∉ tags ∪ weak := by
  intro z
  rcases (s₀.tree.2.dist_ne_of_adj a (s₀.tree.1 root x)).lt_or_gt with l|l
  · exact s₀.out ⟨a,l⟩ z j
  exact s₀.out ⟨a.symm,l⟩ (by rwa [Sym2.eq_swap]) i

lemma entrance : ∃ x ∈ left G root tags weak, Down G root x parent ∧ s(x,parent) ∉ tags ∪ weak := by
  obtain ⟨x,m⟩ := prior s₀.tree s₀.away
  exact ⟨x,near_root s₀.tree s₀.low m.2,m,fun i => m.2.not_ge (s₀.rank _ _ m i)⟩

lemma boundary (i : x ∈ left G root tags weak) (j : y ∉ left G root tags weak)
    (a : G.Adj x y) :
    (∃ z, Down G root y z ∧ s(y,z) ∈ tags ∧ Down G root x y) ∨ s(x,y) ∈ weak := by
  obtain ⟨d,t⟩ := cross s₀.tree i j a
  rcases t with ⟨z,m,l⟩|⟨v,m,l⟩
  · exact .inl ⟨z,m,l,d⟩
  exact .inr ((parent_unique s₀.tree m d) ▸ l)

end Priority

end
end CoulombR12.Successive
