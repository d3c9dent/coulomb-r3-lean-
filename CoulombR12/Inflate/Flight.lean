import CoulombR12.Inflate.Envelope
import CoulombR12.Route.Flow
import CoulombR12.Route.Pulses

/-! A fixed parent and fixed incident forces make the velocity translation invertible with a uniform constant. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
open Route
open scoped Interval
variable {V : Type} [Fintype V] [DecidableEq V] {v y z : V} {p : V → RoughPin}
    {b : Frame V a T} {U : Frame.Pulses b C N} {pred : V → V} {S : Finset V}

def stretch (B : RoughSpatialField) (a T : ℝ) := Real.exp (max 1 B.lip * (T - -a))
lemma stretch_pos (B : RoughSpatialField) (a T : ℝ) : 0 < stretch B a T :=
  Real.exp_pos _

lemma earlier (h : b.depth y < b.depth z) (p : V → RoughPin) (r : RoughPin) :
    b.initial (update p z r) y = b.initial p y :=
  roughArrayForest_ancestor b.G b.tree b.root b.g b.B b.reg.origin ∅ _ _ b.α b.α y
    (fun _ j => update_of_ne (by rintro rfl; exact h.not_ge (b.shallow j)) _ _) (fun _ _ => rfl)

lemma before (h : b.depth y < b.depth z) (p : V → RoughPin) (r : RoughPin) (t : ℝ) :
    b.run (update p z r) y t = b.run p y t := by
  change (b.B.flow b.reg.origin (b.g.integrable y)).atPhase (b.initial _ y) t =
    (b.B.flow b.reg.origin (b.g.integrable y)).atPhase (b.initial _ y) t
  rw [earlier h]

lemma preceding (e : b.edge v y) (ne : y ≠ z) (l : b.depth y ≤ b.depth z)
    (p : V → RoughPin) (r : RoughPin) :
    b.initial (update p z r) y = b.initial p y := by
  have d : b.depth v < b.depth z := by have := b.increasing e; omega
  rw [b.propagate _ e,b.propagate p e,update_of_ne ne,earlier d]

lemma shifted (e : b.edge v y) (p : V → RoughPin) {t : ℝ} (m : t ∈ Icc (-a) T)
    (x u : R3) :
    b.run (update p y (t,x,u)) y t = b.run p v t + (x,u) := by
  have d : b.depth v < b.depth y := by have := b.increasing e; omega
  rw [b.fly e m m (update_self y (t,x,u) p),before d,
    (b.B.flow m (b.g.integrable y)).initial m]

lemma inverse (e : b.edge v y) (p : V → RoughPin) {t : ℝ} (m : t ∈ Icc (-a) T)
    (x u w : R3) :
    Dist.dist u w ≤ stretch b.B a T *
      Dist.dist (b.initial (update p y (t,x,u)) y) (b.initial (update p y (t,x,w)) y) := by
  have h := (b.B.flow_uniform_lip b.reg.origin m (b.g.integrable y)).dist_le_mul
    (b.initial (update p y (t,x,u)) y) (b.initial (update p y (t,x,w)) y)
  change Dist.dist (b.run (update p y (t,x,u)) y t) (b.run (update p y (t,x,w)) y t) ≤
    stretch b.B a T * _ at h
  rw [shifted e _ m,shifted e _ m,dist_add_left,Prod.dist_eq] at h
  exact (le_max_right ..).trans h

end
end CoulombR12.Inflate
