import CoulombR12.Route.Quiet

/-! Uniform parameters for the short ordinary paths, including the physical negative-date constraint. Here h₀ is exactly 10^(-5). -/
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




structure Scale (P : Density T) (a D R L K r₀ C N : ℝ) : Prop where
  large : 1 ≤ N
  sp : P.M*T ≤ D
  cap : 1 ≤ K
  rad : 0 < R
  same : Fits (Window.canonical P) a T D R L K r₀ N
  dual : Twin P a D R L K r₀ N
  pos : 0 < wide N
  unit : wide N ≤ 1
  time : wide N ≤ T
  rough : C*roughDelta N^(150:ℝ) ≤ wide N
  weak : C*coarse N ≤ wide N
  signed : C*N^(-(1/10:ℝ)) ≤ (wide N^(0.01:ℝ))^2

theorem scales (P : Density T) (tp : 0 < T) (an : 0 ≤ a) (ds : P.M*T ≤ D)
    (j : 0 < R) (ln : 0 ≤ L) (kn : 1 ≤ K) (r₀ : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, Scale P a D R L K r₀ C N := by
  have dn := (mul_nonneg P.m_nonneg tp.le).trans ds
  have b := zero_le_one.trans kn
  filter_upwards [fits (Tree.regular P an tp.le) j dn ln b r₀,twin_fit P tp an j dn ln b r₀,
    eventually_ge_atTop (1:ℝ),radius C cn tp,
    constants C cn (show -(1/10:ℝ) < -(0.000002:ℝ)*0.01*(2:ℕ) by norm_num)]
      with N f g n r h
  obtain ⟨p,u,t,v,w⟩ := r
  refine ⟨n,ds,kn,j,f,g,p,u,t,w,v,?_⟩
  have nn := zero_le_one.trans n
  rwa [wide,←Real.rpow_mul nn,←Real.rpow_mul_natCast nn]

lemma permit (h : Scale P a D R L K r₀ C N) {z : RoughPin}
    (e : z.1 < 0 → |z.1| *‖z.2.2‖ ≤ C*N^(-(1/10:ℝ))) :
    Permit (wide N^(0.01:ℝ)) z := fun l => (e l).trans h.signed


end
end CoulombR12.Route
