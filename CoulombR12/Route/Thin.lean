import CoulombR12.Route.Dwell
import CoulombR12.Route.Focus

/-! Transfer the true two-date estimate to any two snapshot times of a fixed hard pair on its admitting prefix. -/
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

def thin (P : Density T) (p : V → RoughPin) (v y : V) (N s ℓ κ : ℝ) :=
  ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 s, |t-u| ≤ ℓ →
    d.snapshot P v y p N t → d.snapshot P v y p N u → |t-u| ≤ span κ N

theorem thin_of (dp : 0 < roughDelta N) (kp : 0 < κ)
    (b : Passages.Lower Q κ f s ℓ) (nn : ∀ t ∈ Icc 0 s, 0 ≤ f t)
    (q : roughDelta N ≤ Q)
    (r : ∀ t ∈ Icc 0 s, f t ≤ dist (d.position P p v t) (d.position P p y t) + N^Jump.snapExp) :
    d.thin P p v y N s ℓ κ := by
  intro t h u j i l e
  apply separation dp kp b nn q h j i
  · rw [two_mul]
    exact (r t h).trans (add_le_add_left l _)
  rw [two_mul]
  exact (r u j).trans (add_le_add_left e _)

theorem thin_rev (b : d.thin P p v y N s ℓ κ) : d.thin P p y v N s ℓ κ := by
  intro t h u j i l e
  exact b t h u j i ((_root_.dist_comm _ _).trans_le l) ((_root_.dist_comm _ _).trans_le e)

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem physical (b : Jump.Scale P C D N) (r : d.Focus G g c₀ v i j y C D R N p e) :
    e.1.1 ∈ Icc 0 T ∧
      (d.change (g (replace i j p e))).snapshot P v y (replace i j p e) N e.1.1 := by
  have i₀ : e.1.1 ∈ Icc 0 T :=
    Icc_subset_Icc b.rates.δpos.le (sub_le_self _ b.rates.δpos.le) r.2.1.first
  have f := (d.at_pin h.field (i:=i) (p:=replace i j p e) (by rw [left]; exact i₀)).mp r.2.2
  rw [left] at f
  exact ⟨i₀,f⟩

theorem fixed_snap (p : V → RoughPin) (j : V) (l r z : RoughPin) :
    (d.change (g (replace i j p (l,z)))).snapshot P v y (replace i j p (l,z)) N t ↔
    (d.change (g (replace i j p (r,z)))).snapshot P v y (replace i j p (r,z)) N t := by
  unfold snapshot position
  rw [h.fixed p j l r z h.before,h.fixed p j l r z h.outside]

end Exit
end Frame

end
end CoulombR12.Route
