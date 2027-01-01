import CoulombR12.Cuts.Theorem

/-! The retained component is rooted in the restored tree, including block edges. -/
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

def Down (G : SimpleGraph H.verts) (root x y : H.verts) :=
  G.Adj x y ∧ G.dist root x < G.dist root y

inductive Kept (G : SimpleGraph H.verts) (root : H.verts) (W : Set H.verts) : H.verts → Prop
  | home : Kept G root W root
  | add {x y : H.verts} : Kept G root W x → Down G root x y → y ∉ W → Kept G root W y

def part (G : SimpleGraph H.verts) (root : H.verts) (W : Set H.verts) : Set H.verts :=
  {x | Kept G root W x}

def sectionTree (G : SimpleGraph H.verts) (V : Set H.verts) : SimpleGraph H.verts where
  Adj x y := G.Adj x y ∧ x ∈ V ∧ y ∈ V
  symm := ⟨fun _ _ a => ⟨a.1.symm,a.2.2,a.2.1⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩

lemma route (s : G ≤ H.coe) (root : H.verts) (W : Set H.verts) :
    Route H (part G root W) root (sectionTree G (part G root W)) := by
  refine ⟨Kept.home,fun _ _ l => s l.1,fun _ _ l => l.2.1,?_⟩
  intro y hy
  change Kept G root W y at hy
  induction hy with
  | home => exact Reachable.refl _
  | add h m n ih =>
    exact ih.trans (Adj.reachable (G:=sectionTree G (part G root W)) ⟨m.1,h,Kept.add h m n⟩)

lemma Down.ne (h : Down G root x y) : y ≠ root := by
  intro e
  have a := h.2
  rw [e,dist_self] at a
  omega

lemma parent_unique (g : G.IsTree) (h : Down G root x y) (h' : Down G root z y) : x = z :=
  Tree.predecessor (z:=fun _ => root) ⟨fun v => g.1 v root,fun _ _ _ => rfl⟩
    g.2 h.1 h.2 h'.1 h'.2

lemma above (g : G.IsTree) (h : Down G root x y) (i : y ∈ part G root W) :
    x ∈ part G root W ∧ y ∉ W := by
  change Kept G root W y at i
  cases i with
  | home => exact (h.ne rfl).elim
  | add a b c => exact ⟨(parent_unique g h b).symm ▸ a,c⟩

lemma cross (g : G.IsTree) (i : x ∈ part G root W) (j : y ∉ part G root W) (m : G.Adj x y) :
    Down G root x y ∧ y ∈ W := by
  have a := g.2.dist_ne_of_adj m (g.1 root x)
  rcases a.lt_or_gt with l|l
  · exact ⟨⟨m,l⟩,by_contra fun b => j (Kept.add i ⟨m,l⟩ b)⟩
  exact (j (above g ⟨m.symm,l⟩ i).1).elim

lemma prior (g : G.IsTree) (e : x ≠ root) : ∃ y, Down G root y x :=
  Tree.entrance (z:=fun _ => root) ⟨fun v => g.1 v root,fun _ _ _ => rfl⟩ e

lemma near_root (g : G.IsTree) (low : ∀ y ∈ W, G.dist root parent ≤ G.dist root y)
    {x : H.verts} (e : G.dist root x < G.dist root parent) : x ∈ part G root W := by
  by_cases a : x = root
  · subst x; exact Kept.home
  obtain ⟨y,b⟩ := prior g a
  have u := b.2
  exact Kept.add (near_root g low (u.trans e)) b (fun q => e.not_ge (low x q))
termination_by G.dist root x

end
end CoulombR12.Successive
