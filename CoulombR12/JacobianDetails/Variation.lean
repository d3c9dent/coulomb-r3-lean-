import CoulombR3.Section3.CoordinatesInsert

/-! First variation of the pinned measurement and the on-diagonal Green position, for every input, label and time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

/-- Derivative as an integral with the initial vector fixed.
At the impulse time the direct term disappears from every position row. -/
theorem variation (fit : L.Fits a) (B : Path a (Op (State n))) (r : ℝ) :
    let C := stage A B r
    (∀ x : Phases V, HasDerivAt (fun s => L.matrix ha (stage A B s) x)
      (∫ u in Icc 0 a, L.source ha C u (curve ha B u (Layout.forward ha C u x))) r) ∧
    (∀ u (i : V) (x : R3) (j : Fin n),
       (L.column ha C u i x u j).1 =
         -(Layout.forward ha C u (undo (L.matrix ha C) (L.source ha C u (fire i x))) j).1) := by
  intro C
  constructor
  · intro x
    have d := L.derivative ha A B r x
    rw [L.first_integral ha fit] at d
    exact d
  intro u i x j
  unfold Layout.column Layout.green
  rw [sub_apply,kick_diag,Pi.sub_apply,fire_apply]
  change 0 - (Layout.forward ha C u (undo (L.matrix ha C) (L.source ha C u (fire i x))) j).1 = _
  rw [zero_sub]

end
end CoulombR12.JacobianDetails
