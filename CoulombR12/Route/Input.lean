import CoulombR12.Route.Pulses
import CoulombR12.Route.JumpPath

/-! Derive the two lower impulse bounds from the retained velocity, even when the initial root law has no rotational symmetry. -/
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

namespace Pulses
variable {d} (U : Pulses d C N)

def live (ν : V → Measure RoughPin) :=
  ∀ i j, roughChild d.G d.tree d.root U.H i j →
    Jump.invariant (roughInteriorLaw (roughDelta N) T (ν j))

theorem velocity (cp : 0 ≤ C) (w : roughChild d.G d.tree d.root U.H i j)
    {y : RoughPin} (k : y ∈ U.valid j) :
    ‖y.2.2‖ ≤ C*U.Q j y ∧ C*U.Q j y ≤ C ∧ (U.pulse j y).cost ≤ C := by
  obtain ⟨_,l,b⟩ := U.hard _ _ w _ k
  have n : 0 ≤ ∫ t in Icc (-a) T, ‖U.F j y t‖ := integral_nonneg fun _ => norm_nonneg _
  have v := norm_nonneg y.2.1
  have r := norm_nonneg y.2.2
  have m := mul_le_of_le_one_right cp l
  have f : (U.pulse j y).cost ≤ ∫ t in Icc (-a) T, ‖U.F j y t‖ :=
    setIntegral_mono_set (U.int _ _).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Icc_subset_Icc d.reg.origin.1 le_rfl).eventuallySubset
  exact ⟨by linarith,m,by linarith⟩

theorem large_q (cp : 0 < C) (w : roughChild d.G d.tree d.root U.H i j)
    {y : RoughPin} (k : y ∈ U.valid j) (v : C*roughDelta N ≤ ‖y.2.2‖) :
    roughDelta N ≤ U.Q j y :=
  (mul_le_mul_iff_right₀ cp).mp (v.trans (U.velocity cp.le w k).1)

theorem input (cp : 0 < C) (w : roughChild d.G d.tree d.root U.H i j)
    {y : RoughPin} (k : y ∈ U.valid j) (v : C*roughDelta N ≤ ‖y.2.2‖)
    (t : y.1 ∈ Icc (roughDelta N) (T-roughDelta N)) (i : ‖y.2.1‖ ≤ Jump.width C N) :
    Jump.Admits (U.pulse j) y C (Jump.duration N) (Jump.width C N) (roughDelta N) := by
  obtain ⟨l,r,m⟩ := U.velocity cp.le w k
  refine ⟨t,i,l.trans r,m,?_,?_,?_⟩
  · have j₀ := (U.kick _ _ w _ k t _ (Or.inl rfl)).1
    have small : {t ∈ Icc (0:ℝ) T | Jump.duration N ≤ |t-y.1|} ⊆
        {t ∈ Icc (-a) T | Jump.duration N ≤ |t-y.1|} :=
      fun _ b => ⟨Icc_subset_Icc d.reg.origin.1 le_rfl b.1,b.2⟩
    have c : {t ∈ Icc (-a) T | Jump.duration N ≤ |t-y.1|} ⊆ Icc (-a) T := fun _ h => h.1
    exact (setIntegral_mono_set ((U.int j y).mono_set c).norm (Eventually.of_forall
      fun _ => norm_nonneg _) small.eventuallySubset).trans j₀
  · intro b h
    rw [Jump.same]
    exact (div_le_div_of_nonneg_right (U.large_q cp w k v) cp.le).trans
      (U.kick _ _ w _ k t _ h).2
  intro R₁ z e
  subst y
  exact U.rot _ _ w R₁ z k t

end Pulses
end Frame


end
end CoulombR12.Route
