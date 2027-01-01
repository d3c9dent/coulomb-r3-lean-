import CoulombR12.Inflate.Distance

/-! The current translation is the only varying input to this velocity section. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type} [Fintype V] [DecidableEq V] {a T N C : ℝ}
    {v y : V} {p q : V → RoughPin} {b : Route.Frame V a T} {U : b.Pulses C N}

lemma forces_congr (h : ∀ x, p x ≠ q x → b.ordinary U.H x) :
    U.forces p = U.forces q := by
  apply (roughIncident_inputs b.G b.tree b.root U.H U.F U.int U.meas).1
  intro x m j
  exact by_contra fun d => h x d m j

lemma agree_gap (a₁ : b.edge v y)
    (h : ∀ x, p x ≠ q x → b.ordinary U.H x ∧ b.depth y ≤ b.depth x) :
    Inflate.gap U (fun _ => v) y p = Inflate.gap U (fun _ => v) y (update q y (p y)) := by
  let r := update q y (p y)
  have e (x) (m : p x ≠ r x) : b.ordinary U.H x ∧ b.depth y ≤ b.depth x := by
    by_cases d : x = y
    · subst x
      exact (m (update_self y (p y) q).symm).elim
    exact h x (by rwa [show r x = q x from update_of_ne d _ _] at m)
  have f : U.forces p = U.forces r := forces_congr (fun x l => (e x l).1)
  let b' := b.change (U.forces r)
  have prev : b'.initial p v = b'.initial r v := by
    apply roughArrayForest_ancestor b.G b.tree b.root (U.forces r) b.B b.reg.origin ∅
    · intro x hx
      by_contra t
      have d := b.increasing a₁
      have l := b.shallow (x:=x) (y:=v) hx
      have j := (e x t).2
      omega
    exact fun _ _ => rfl
  have now : b'.initial p y = b'.initial r y := by
    rw [b'.propagate _ a₁,b'.propagate r a₁,prev,show r y = p y from update_self ..]
  unfold Inflate.gap
  rw [f]
  exact congrArg₂ Dist.dist now prev

end
end CoulombR12.MixedPins
