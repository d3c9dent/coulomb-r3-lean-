import CoulombR12.Route.Vary

/-! Original signed hard data. The interior rotation requirement is imposed only for valid rotated pins and only at times used by the jump. -/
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

structure Pulses (d : Frame V a T) (C N : ℝ) where
  H : SimpleGraph V
  matching : ∀ {v x y}, H.Adj v x → H.Adj v y → x = y
  F : V → RoughPin → ℝ → R3
  int : ∀ i e, IntegrableOn (F i e) (Icc (-a) T)
  meas : ∀ i, Measurable (uncurry (F i))
  valid : V → Set RoughPin
  Q : V → RoughPin → ℝ
  hard : ∀ i j, roughChild d.G d.tree d.root H i j → ∀ e ∈ valid j,
    e.1 ∈ Icc (-(roughDelta N)) T ∧ Q j e ≤ 1 ∧
      ‖e.2.1‖ + ‖e.2.2‖ + (∫ t in Icc (-a) T, ‖F j e t‖) ≤ C*Q j e
  kick : ∀ i j, roughChild d.G d.tree d.root H i j → ∀ e ∈ valid j,
    e.1 ∈ Icc (roughDelta N) (T-roughDelta N) →
    ∀ z, Jump.signed (Jump.duration N) z →
      (∫ t in {t ∈ Icc (-a) T | Jump.duration N ≤ |t-e.1|}, ‖F j e t‖) ≤ C*Jump.duration N ∧
      Q j e / C ≤ ‖roughKick (F j) z e‖
  rot : ∀ i j, roughChild d.G d.tree d.root H i j →
    ∀ r e, Rotation.act (r,e) ∈ valid j → e.1 ∈ Icc (roughDelta N) (T-roughDelta N) →
      ∀ t, F j (Rotation.act (r,e)) t = Rotation.matrix r (F j e t)

namespace Pulses
variable {d} (U : Pulses d C N)

def forces := d.incident U.H U.F U.int
def pulse (i : V) (p : RoughPin) : Force T :=
  ⟨U.F i p,(U.int i p).mono_set (Icc_subset_Icc d.reg.origin.1 le_rfl)⟩

theorem local_forces : Tree.localForces d.G d.tree d.root U.forces :=
  d.localized _ _ _ U.meas

theorem indep (h : d.ordinary U.H i) : independent U.forces i := by
  intro p q t
  refine (roughIncident_inputs d.G d.tree d.root U.H U.F U.int U.meas).1 p q ?_
  intro y b m
  exact t y (by rintro rfl; exact h b m)

theorem change (z : d.B = Window.canonical P) (l : d.edge o i) (r : d.edge i j)
    (v : d.ordinary U.H i) (w : U.H.Adj i j) :
    d.Change P U.forces (U.pulse j) o i j := by
  obtain ⟨h,k⟩ := r
  exact ⟨z,l,⟨h,k⟩,U.indep v,U.local_forces,fun p =>
    roughIncident_signs d.G d.tree d.root U.H U.F U.int U.matching p ⟨h,k,w⟩⟩

end Pulses
end Frame


end
end CoulombR12.Route
