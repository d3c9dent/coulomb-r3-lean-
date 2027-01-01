import CoulombR12.Inflate.Flight

/-! The comparison distance depends only on ancestor translations and on the retained hard pins. -/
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

def gap (U : Frame.Pulses b C N) (pred : V → V) (y : V) (p : V → RoughPin) :=
  Dist.dist ((b.change (U.forces p)).initial p y)
    ((b.change (U.forces p)).initial p (pred y))

lemma gap_meas (U : Frame.Pulses b C N) (pred : V → V) (y : V) :
    Measurable (gap U pred y) := by
  have m (j) : Measurable fun p => (b.change (U.forces p)).initial p j :=
    rough_pulse_phase_measurable b.G b.tree b.root U.forces
      (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).2.1 b.B b.reg.origin ∅ id
      (fun _ => b.α) (fun k => measurable_pi_apply k) (fun _ => measurable_const) j
  exact (m y).dist (m (pred y))

lemma same_force (h : b.ordinary U.H z) (p : V → RoughPin) (x : RoughPin) :
    U.forces (update p z x) = U.forces p :=
  U.indep h _ _ (fun _ m => update_of_ne m _ _)

lemma past (e : b.edge (pred y) y) (h : b.ordinary U.H z)
    (ne : y ≠ z) (l : b.depth y ≤ b.depth z) (p : V → RoughPin) (x : RoughPin) :
    gap U pred y (update p z x) = gap U pred y p := by
  have d : b.depth (pred y) < b.depth z := by have := b.increasing e; omega
  unfold gap
  rw [same_force h,preceding (b:=b.change (U.forces p)) (v:=pred y) e ne l,
    earlier (b:=b.change (U.forces p)) (y:=pred y) (z:=z) d]

theorem fixed_gap (e : b.edge (pred y) y) (h : b.ordinary U.H y) (p : V → RoughPin) :
    Sections a T (stretch b.B a T) (fun x => gap U pred y (update p y x)) := by
  have d : b.depth (pred y) < b.depth y := by have := b.increasing e; omega
  intro t m x u w
  dsimp only [gap]
  simp only [same_force h]
  let b' := b.change (U.forces p)
  rw [earlier (b:=b') (y:=pred y) (z:=y) d,earlier (b:=b') (y:=pred y) (z:=y) d]
  exact (inverse (b:=b') (v:=pred y) (y:=y) e p m x u w).trans
    (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ (b'.initial p (pred y)))
      (stretch_pos b.B a T).le)

theorem geometry (U : Frame.Pulses b C N)
    (edge : ∀ i ∈ S, b.edge (pred i) i) (free : ∀ i ∈ S, b.ordinary U.H i) :
    Geometry a T (stretch b.B a T) b.depth S (gap U pred) :=
  ⟨fun i _ => gap_meas _ _ i,fun i u j v => past (edge i u) (free j v),
    fun i u => fixed_gap (edge i u) (free i u)⟩

end
end CoulombR12.Inflate
