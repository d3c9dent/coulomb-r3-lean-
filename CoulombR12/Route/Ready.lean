import CoulombR12.Route.Cash

/-! One common large-N threshold for all orientations of short paths with an incident hard edge. -/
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

structure Ready (P : Density T) (a C D R L K r₀ ℓ κ N : ℝ) : Prop where
  ordinary : Scale P a D R L K r₀ C N
  fit : Jump.Fits P a C D R L K r₀ N
  cell : 0 < ℓ
  slope : 0 < κ
  terminal : ∃ B, budget (Window.canonical P) a T (D+R) R B ∧
    dues P a R ℓ κ B C D N (major L r₀ N) (ENNReal.ofReal K)*ENNReal.ofReal K^300 ≤
      ENNReal.ofReal (gain N)

theorem ready (P : Density T) (tp : 0 < T) (an : 0 ≤ a) (ds : P.M*T ≤ D)
    (j : 0 < R) (ln : 0 ≤ L) (kn : 1 ≤ K) (r₀ : ℝ) (cp : 1 ≤ C) (lp : 0 < ℓ) (kp : 0 < κ) :
    ∀ᶠ N : ℝ in atTop, Ready P a C D R L K r₀ ℓ κ N := by
  have dn := (mul_nonneg P.m_nonneg tp.le).trans ds
  obtain ⟨B,_,m⟩ := Branch.same_branch (Tree.regular P an tp.le) j (add_nonneg dn j.le)
  filter_upwards [scales P tp an ds j ln kn r₀ (zero_le_one.trans cp),
    Jump.fits P tp.le cp dn j ln a K r₀,settle P a R ℓ κ B C D r₀ K ln] with N u w v
  exact ⟨u,w,lp,kp,B,m,v⟩

end Frame

end
end CoulombR12.Route
