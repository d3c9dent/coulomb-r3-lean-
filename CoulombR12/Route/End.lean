import CoulombR12.Route.Flow

/-! Recover the opposite target and the downstream volume-preserving map from the original uncut forest. -/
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

namespace Frame
variable (d : Frame V a T)


def Meet (p : V → RoughPin) (x y : V) (D η : ℝ) :=
  d.Bound p x D ∧ d.Bound p y D ∧
    ∃ t ∈ Icc 0 T, ‖(d.run p x t).1 - (d.run p y t).1‖ ≤ η

theorem flip (h : d.Meet p x y D η) : d.Meet p y x D η := by
  obtain ⟨l,r,t,ht,h⟩ := h
  exact ⟨r,l,t,ht,(norm_sub_rev ..).le.trans h⟩

theorem ending (p : V → RoughPin) (h : d.below j x) (b : d.depth i ≤ d.depth j)
    (l : ¬ d.under i y) (r : ¬ d.under j y)
    (e₀ : ∃ e, d.Meet (replace i j p e) x y D η) :
    ∃ F : Branch.End T D, ∀ e, d.Meet (replace i j p e) x y D η →
      d.initial (replace i j p e) j ∈ F.ok η := by
  obtain ⟨e,g⟩ := e₀
  have target := d.speed g.2.1
  rw [d.unchanged p e l r] at target
  obtain ⟨Φ,f,k⟩ := d.suffix p h b
  let ψ := fun (t : ℝ) (z : PhasePoint) =>
    (d.B.flow d.reg.origin (d.g.integrable x)).atPhase (Φ z) t
  have mp (t : ℝ) (ht : t ∈ Icc 0 T) : MeasurePreserving (ψ t) volume volume :=
    (d.B.flow_measurePreserving d.reg.origin
      (show t ∈ Icc (-a) T from ⟨d.reg.origin.1.trans ht.1,ht.2⟩) (d.g.integrable x)
      d.reg.sym).comp f
  refine ⟨⟨ψ,fun t => (d.run p y t).1,mp,target⟩,?_⟩
  intro a₀ u
  let q := replace i j p a₀
  have eq (s : ℝ) : ψ s (d.initial q j) = d.run q x s := by
    unfold ψ
    rw [←k a₀]
    rfl
  change (∀ t ∈ Icc 0 T, ‖(ψ t (d.initial q j)).2‖ ≤ D) ∧
    Branch.Speed (fun t => (ψ t (d.initial q j)).1) T D ∧
      ∃ t ∈ Icc 0 T, ‖(ψ t (d.initial q j)).1 - (d.run p y t).1‖ ≤ η
  simp only [eq]
  refine ⟨fun t ht => u.1 t ⟨d.reg.origin.1.trans ht.1,ht.2⟩,d.speed u.1,?_⟩
  rw [←d.unchanged p a₀ l r]
  exact u.2.2

end Frame

end
end CoulombR12.Route
