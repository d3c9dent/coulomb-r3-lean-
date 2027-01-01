import CoulombR12.Route.Cross
import CoulombR12.Route.Column

/-! Upper bound for all measurable snapshot subevents when there is an ordinary pin on the other branch. -/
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


def Focus (G : Gate P) (g : (V → RoughPin) → RoughVertexForces V (-a) T)
    (c : Sym2 V) (v i j y : V) (C D R N : ℝ) (p : V → RoughPin) (e : RoughPin × RoughPin) :=
  d.recorded G g c (replace i j p e) i y C D R N ∧ Jump.Kept T C (roughDelta N) e ∧
    replace i j p e ∈ d.snap g i v y N

namespace Exit
variable {d} (h : d.Exit P g c₀ v i y)
include h

theorem along (b : Jump.Scale P C D N) (k : d.Split v w i j)
    (hj : d.free c₀ j) (st : stable g i j)
    (r : d.Focus G g c₀ v i j y C D R N p e) :
    (d.change (g p)).Along i j v y p D R (N^Jump.snapExp) e := by
  obtain ⟨⟨s,f⟩,c,u⟩ := r
  have l := (f.pin i h.free).1
  have t := (f.pin j hj).1
  rw [left] at l
  rw [right (d.different k)] at t
  have j₁ : e.1.1 ∈ Icc 0 T :=
    Icc_subset_Icc b.rates.δpos.le (sub_le_self _ b.rates.δpos.le) c.first
  have n := (d.at_pin h.field (p:=replace i j p e) (i:=i) (by rw [left]; exact j₁)).mp u
  have d₀ := f.speed _ h.inside
  unfold snapshot position at n
  rw [st,left,(d.change (g p)).path_eq h.field _ _ j₁,
    (d.change (g p)).path_eq h.field _ _ j₁] at n
  rw [st] at d₀
  exact ⟨l,t,d₀,n⟩

omit [∀ x, IsFiniteMeasure (ν x)] in
theorem cross_cost (b : Jump.Scale P C D N) (k : d.Split v w i j) (via : d.via j y)
    (hj : d.free c₀ j) (st : stable g i j) (rp : 0 < R)
    (l : ν i ≤ A • FreePin.ref a T R m) (r : ν j ≤ A • FreePin.ref a T R n)
    (me : MeasurableSet U) (q : budget d.B a T (D+R) R K)
    (u : ∀ e ∈ U, d.Focus G g c₀ v i j y C D R N p e) :
    ((ν i).prod (ν j)) U ≤ A*A*ENNReal.ofReal (K*(N^Jump.snapExp)^(0.01:ℝ)) := by
  have := ref_finite rp a T m
  have := ref_finite rp a T n
  have n₀ := zero_lt_one.trans b.one
  have n₁ := Real.rpow_pos_of_pos n₀ Jump.snapExp
  have n₂ := Real.rpow_lt_one_of_one_lt_of_neg b.one (by norm_num [Jump.snapExp] : Jump.snapExp < 0)
  refine (dominated l r U).trans (mul_le_mul_right ?_ _)
  rw [←(Measure.measurePreserving_swap (μ:=FreePin.ref a T R n)
    (ν:=FreePin.ref a T R m)).measure_preimage me.nullMeasurableSet]
  exact q _ n₁ n₂.le n m inferInstance inferInstance _ (me.preimage measurable_swap)
    ((d.change (g p)).cross p (v:=v) (w:=w) (i:=i) (j:=j) (y:=y) ⟨k.left,k.right,k.lr,k.rl⟩ via h.outside b.rates.dn rp.le
      (fun e he => h.along b k hj st (u e he)))

end Exit
end Frame

end
end CoulombR12.Route
