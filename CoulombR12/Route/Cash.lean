import CoulombR12.Route.Only
import CoulombR12.Route.Dues

/-! Combine exclusions, the snapshot and the integrated launch, in the same pair law. -/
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

theorem cash (b : Jump.Scale P C D N) (comp : Jump.Compatible G N) (rp : 0 < R)
    (hj : d.free c₀ j) (ne : i ≠ j) (m₀ : ∀ x, ν x univ ≤ M)
    (l : ν i ≤ A • FreePin.ref a T R m) (r : ν j ≤ A • FreePin.ref a T R n)
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (me : MeasurableSet E) (t : ∀ p ∈ E, d.recorded G g c₀ p i y C D R N)
    (p : V → RoughPin)
    (snapshots : ∀ U ⊆ replace i j p ⁻¹' E, MeasurableSet U →
      (∀ e ∈ U, d.Focus G g c₀ v i j y C D R N p e) →
      ((ν i).prod (ν j)) U ≤ photos T R ℓ κ K N A M) :
    ((ν i).prod (ν j)) (replace i j p ⁻¹' E) ≤ dues P a R ℓ κ K C D N A M := by
  let L := replace i j p ⁻¹' E
  let D₁ := Jump.missed T C (roughDelta N)
  have f := restricted i j p me
  have c := Jump.missed_meas T C (roughDelta N)
  have dp := b.rates.δpos
  have j₀ := d.reg.origin.1.trans d.reg.origin.2
  refine Jump.separate f c ((measure_mono inter_subset_right).trans
    (Jump.discard j₀ (zero_lt_one.trans_le b.cp) rp dp b.small l r (m₀ i) (m₀ j))) ?_
  have good (e) (u : e ∈ L \ D₁) : Jump.Kept T C (roughDelta N) e := by
    obtain ⟨s,z⟩ := t _ u.1
    have y := z.pin i h.free
    have w := z.pin j hj
    rw [left] at y
    rw [right ne] at w
    exact Jump.keep b.cp dp ⟨y.2.2.2,y.1.1.2,w.2.2.2,w.1.1.2⟩ u.2
  have q := restricted i j p (d.snap_meas g hg i v y N)
  refine Jump.separate (f.diff c) q (snapshots _ (fun _ e => e.1.1)
    ((f.diff c).inter q) (fun e u => ⟨t _ u.1.1,good e u.1,u.2⟩)) ?_
  refine (h.column (p:=p) b comp rp l ((f.diff c).diff q) ?_).trans (mul_le_mul_right (m₀ j) _)
  exact fun e u => ⟨t _ u.1.1,Icc_subset_Icc dp.le (sub_le_self T dp.le) (good e u.1).first,u.2⟩

end Exit
end Frame

end
end CoulombR12.Route
