import CoulombR12.Route.Thin

/-! When just one hard pair remains in the snapshot, a single time variable pays for all short cells and for all stopped prefixes. -/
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
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}

namespace Frame
variable (d : Frame V a T)

open Probe
attribute [local irreducible] Density.move Force.go
variable {G : Gate P} {s₀ : ℝ} {H₀ : Force T} {Z : ℝ → R3} {X : ℝ → PhasePoint}
    {π : RoughPin → Force T}
variable {c₀ : Sym2 V}

variable {ℓ κ Q : ℝ} {f : ℝ → ℝ}

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem only_cost (b : Jump.Scale P C D N) (lp : 0 < ℓ) (rp : 0 < R)
    (l : ν i ≤ A • FreePin.ref a T R m) (me : MeasurableSet U)
    (q : ∀ e ∈ U, d.Focus G g c₀ v i j y C D R N p e)
    (g₀ : ∀ e ∈ U, ∃ s, e.1.1 ≤ s ∧
      (d.change (g (replace i j p e))).thin P (replace i j p e) v y N s ℓ κ) :
    ((ν i).prod (ν j)) U ≤ cell_cost T ℓ κ N (A * ENNReal.ofReal (size R)) * ν j univ := by
  refine Fork.cols me MeasurableSet.univ (fun _ _ => trivial) ?_
  intro z _
  refine cover_cost lp (Jump.clock_of rp l) (fun e he => (h.physical b (q (e,z) he)).1) ?_
  intro e he w hw ord u
  obtain ⟨s,t,k⟩ := g₀ (w,z) hw
  obtain ⟨a,r⟩ := h.physical b (q (e,z) he)
  obtain ⟨c,v₀⟩ := h.physical b (q (w,z) hw)
  exact k e.1 ⟨a.1,ord.trans t⟩ w.1 ⟨c.1,t⟩ u ((h.fixed_snap p j e w z).mp r) v₀

end Exit
end Frame

end
end CoulombR12.Route
