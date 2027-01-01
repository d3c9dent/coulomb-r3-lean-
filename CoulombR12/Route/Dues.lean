import CoulombR12.Route.Thin

/-! Absorb all costs from the terminal comparison, including both snapshot bounds and the masses of up to 300 pin measures. -/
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

def photos (T R ℓ κ K N : ℝ) (A M : ℝ≥0∞) :=
  A*A*ENNReal.ofReal (K*(N^Jump.snapExp)^(0.01:ℝ)) +
  cell_cost T ℓ κ N (A * ENNReal.ofReal (size R)) * M

def dues (P : Density T) (a R ℓ κ K C D N : ℝ) (A M : ℝ≥0∞) :=
  Jump.removal a T R C (roughDelta N) A M + (photos T R ℓ κ K N A M + A*fee P D N*M)

open Jump in
theorem settle (P : Density T) (a R ℓ κ K C D r₀ M : ℝ) (ln : 0 ≤ L) :
    ∀ᶠ N : ℝ in atTop, dues P a R ℓ κ K C D N (major L r₀ N) (ENNReal.ofReal M) *
      ENNReal.ofReal M^300 ≤ ENNReal.ofReal (gain N) := by
  have u := Order.logarithms L r₀ ln
  have c := Order.num M
  have j := Order.direct P D (s:=freeExp) (t:=0.001) le_rfl (by norm_num)
  have d := Order.removed a T R C M r₀ ln
  have b : Order (snapExp * 0.01) (fun N : ℝ => ENNReal.ofReal (K*(N^snapExp)^(0.01:ℝ))) := by
    refine (Order.coeff K _).congr ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N n
    rw [Real.rpow_mul n]
  have x := (u.mul u).mul b
  have y : Order (snapExp-exponent) (fun N : ℝ => ENNReal.ofReal (2*span κ N)) := by
    simpa only [span,roughDelta,exponent,mul_assoc] using
      Order.quotient (2*(2/κ)) snapExp exponent
  have g := Order.const (Passages.count T ℓ : ℝ≥0∞) (by simp)
  have o := (g.mul ((u.mul (Order.num (size R))).mul y)).mul c
  have z := d.add ((x.add o).add ((u.mul j).mul c))
  have w := Order.const (ENNReal.ofReal M^300) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  exact (z.mul w).absorb (t:= -Initial.ud) (by
    norm_num [Order.small,logExp,snapExp,exponent,Initial.ud,max_def])

end Frame

end
end CoulombR12.Route
