import CoulombR12.Route.Exit

/-! The cut goes back to its second date. Holding that date fixed gives a volume-preserving endpoint map. -/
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

set_option maxHeartbeats 480000

theorem stationary (dn : 0 ≤ D) (tn : 0 ≤ T) (ψ : PhasePoint → PhasePoint)
    (m : MeasurePreserving ψ volume volume) (l : R3) (p : ℝ) :
    ∃ F : Branch.End T D, ∀ z, ‖(ψ z).2‖ ≤ D → dist l (ψ z).1 ≤ p → z ∈ F.ok p := by
  have speed (x : R3) : Branch.Speed (fun _ => x) T D := by
    intro u _ v _
    rw [sub_self,norm_zero]
    exact mul_nonneg dn (abs_nonneg _)
  refine ⟨⟨fun _ => ψ,fun _ => l,fun _ _ => m,speed l⟩,?_⟩
  intro z g b
  exact ⟨fun _ _ => g,speed (ψ z).1,0,left_mem_Icc.mpr tn,
    (dist_eq_norm _ _).symm.trans_le ((_root_.dist_comm _ _).trans_le b)⟩

theorem arrest (dn : 0 ≤ D) (rn : 0 ≤ R) (k : RoughActualCut d.B (-a) T)
    (zero : k.exitPositionOffset = 0) (ht : t ∈ Icc (-a) T) (l : R3) :
    ∃ F : Branch.End T (D+R), ∀ Z : PhasePoint, ‖Z.2‖ ≤ R → ‖(k.parent Z.1 t).2‖ ≤ D →
      dist l (k.parent Z.1 t).1 ≤ η → k.cut ht Z ∈ F.ok η := by
  let ψ := fun z : PhasePoint => (d.B.flow d.reg.origin k.exitForce_int).atPhase z t
  have m : MeasurePreserving ψ volume volume :=
    d.B.flow_measurePreserving d.reg.origin ht k.exitForce_int d.reg.sym
  obtain ⟨F,b⟩ := stationary (add_nonneg dn rn) d.reg.origin.2 ψ m l η
  refine ⟨F,?_⟩
  intro Z g u e
  have h : ψ (k.cut ht Z) = k.secondPhase t Z :=
    (d.B.flow_restart ht d.reg.origin ht k.exitForce_int (k.secondPhase t Z)).trans
      ((d.B.flow ht k.exitForce_int).initial ht (k.secondPhase t Z))
  apply b
  · rw [h]
    exact (norm_add_le (k.parent Z.1 t).2 Z.2).trans (add_le_add u g)
  rw [h,RoughActualCut.secondPhase,zero,add_zero]
  exact e

end Frame

end
end CoulombR12.Route
