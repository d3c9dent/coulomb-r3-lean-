import CoulombR12.Route.Two
import CoulombR3.Section2.RoughShortTerminal

/-! Frozen data for a pair of varied ordinary pins. All vertex trajectories are ATG forest trajectories on the entire signed interval. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}

structure Frame (V : Type u) [Fintype V] [DecidableEq V] (a T : ℝ) where
  G : SimpleGraph V
  tree : G.IsTree
  adj : DecidableRel G.Adj
  root : V
  B : RoughSpatialField
  reg : Tree.Regular B a T
  g : RoughVertexForces V (-a) T
  α : V → PhasePoint

namespace Frame
attribute [instance] Frame.adj
variable (d : Frame V a T)

def depth (x : V) := d.G.dist d.root x
def under (x y : V) := x ∈ (treePath d.G d.tree d.root y).support
def edge (x y : V) :=
  ∃ h : 0 < d.G.dist d.root y, treeParent d.G d.tree d.root y h = x

def forest (p : V → RoughPin) := roughArrayForest d.G d.tree d.root d.g d.reg.origin ∅ p
def initial (p : V → RoughPin) (x : V) := (d.forest p).vertexPhase d.B d.reg.origin d.α x
def run (p : V → RoughPin) (x : V) (t : ℝ) :=
  (d.forest p).vertexAt d.B d.reg.origin (d.g.integrable x) d.α x t

def Bound (p : V → RoughPin) (x : V) (D : ℝ) :=
  ∀ t ∈ Icc (-a) T, ‖(d.run p x t).2‖ ≤ D

lemma origin (p : V → RoughPin) (x : V) : d.run p x 0 = d.initial p x :=
  (d.B.flow d.reg.origin (d.g.integrable x)).initial d.reg.origin _

theorem increasing (h : d.edge x y) : d.depth x + 1 = d.depth y := by
  obtain ⟨h,rfl⟩ := h
  exact (treeParent_spec d.G d.tree d.root y h).2

theorem shallow (h : d.under x y) : d.depth x ≤ d.depth y := by
  let l := treePath d.G d.tree d.root y
  exact (d.G.dist_le (l.takeUntil x h)).trans
    ((l.length_takeUntil_le_length h).trans_eq (treePath_length ..))

theorem fixed (p : V → RoughPin) (e : RoughPin × RoughPin)
    (l : ¬ d.under i x) (r : ¬ d.under j x) :
    d.initial (replace i j p e) x = d.initial p x :=
  roughArrayForest_ancestor d.G d.tree d.root d.g d.B d.reg.origin ∅ _ _ d.α d.α x
    (fun y hy => other (by rintro rfl; exact l hy) (by rintro rfl; exact r hy) p e)
    (fun _ _ => rfl)

theorem unchanged (p : V → RoughPin) (e : RoughPin × RoughPin)
    (l : ¬ d.under i x) (r : ¬ d.under j x) :
    d.run (replace i j p e) x = d.run p x := by
  funext t
  change (d.B.flow d.reg.origin (d.g.integrable x)).atPhase (d.initial _ x) t =
    (d.B.flow d.reg.origin (d.g.integrable x)).atPhase (d.initial _ x) t
  rw [d.fixed p e l r]

end Frame


end
end CoulombR12.Route
