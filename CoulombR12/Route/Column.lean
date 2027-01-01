import CoulombR12.Route.Exit

/-! Integrate the terminal time and velocity while fixing every other pin, also when the other selected pin is hard. -/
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

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem column (b : Jump.Scale P C D N) (comp : Jump.Compatible G N) (rp : 0 < R)
    (l : ν i ≤ A • FreePin.ref a T R m) (me : MeasurableSet U)
    (t : ∀ e ∈ U, d.recorded G g c₀ (replace i j p e) i y C D R N ∧
      e.1.1 ∈ Icc 0 T ∧ replace i j p e ∉ d.snap g i v y N) :
    ((ν i).prod (ν j)) U ≤ A * fee P D N * ν j univ := by
  refine Fork.cols me MeasurableSet.univ (fun _ _ => trivial) ?_
  intro z _
  let S := (fun l : RoughPin => (l,z)) ⁻¹' U
  rcases S.eq_empty_or_nonempty with w|⟨u,hu⟩
  · change ν i S ≤ _
    rw [w,measure_empty]
    exact bot_le
  let q := replace i j p (u,z)
  obtain ⟨s,a⟩ := (t (u,z) hu).1
  have v₀ := (d.change (g q)).path_speed (P:=P) h.field (a.speed y h.inside)
  refine direct_cost b.one b.rates.dn rp comp l ((d.change (g q)).path_cont P q v)
    ((d.change (g q)).path_cont P q y).fst v₀
    (me.preimage (measurable_id.prodMk measurable_const)) ?_
  intro r hr
  obtain ⟨⟨s,k⟩,f,o⟩ := t (r,z) hr
  let w := replace i j p (r,z)
  have a₁ : (w i).1 ∈ Icc 0 T := by rw [show w i = r from left ..]; exact f
  have a₂ := (d.change (g w)).terminal h.field h.link b k h.free h.inside a₁
    (h.force w) (fun e => o ((d.at_pin h.field a₁).mpr e))
  change seen G ((d.change (g w)).path P w v) ((d.change (g w)).position P w y) D N (w i) at a₂
  unfold w at a₂
  rw [left,h.fixed p j r u z h.before,h.anchor p j r u z] at a₂
  exact ⟨f,a₂⟩

end Exit
end Frame

end
end CoulombR12.Route
