import CoulombR12.Jump.Retain

/-! The ordinary-then-hard path with native signed measures. This includes the endpoint, velocity and clock exclusions before using Haar invariance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
attribute [local irreducible] Force.go
variable {F : RoughPin → Force T} {e : RoughPin} {h f b₀ : ℝ}
variable {K : Set PhasePoint} {p₀ p₁ p₂ : ℝ}
variable {ν : Measure RoughPin} [IsFiniteMeasure ν] {E : Set (R3 × RoughPin)}
    {W : ℝ≥0∞}
open Probe
variable {M₀ : ℝ≥0∞} {G : Gate P} {L : Set (Launch × RoughPin)}
variable {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {B : Set (RoughPin × RoughPin)} {μ : Measure RoughPin} [IsFiniteMeasure μ]
    {α β : ℝ≥0∞}

structure Control (G : Gate P) (C D R h η δ : ℝ) where
  A : ℝ
  p₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  split : ℝ
  rate : Rates P C D h η δ p₀ p₁ p₂
  cap : 1 ≤ C
  narrow : C*δ ≤ 1
  rad : 0 < R
  post : 0 < p₂
  small : (growth P+1)*p₂ ≤ 1
  pre : 0 < p₀
  direct_pos : 0 < p₁
  local_size : p₁ ≤ δ
  split_pos : 0 < split
  room : p₁+G.drift ≤ G.radius
  bad : Fork.BadLength P A

def Control.cost (u : Control G C D R h η δ) (a : ℝ) (α M : ℝ≥0∞) :=
  removal a T R C δ α M + α * bill P u.A C D R δ u.p₀ u.p₁ u.p₂ u.split
    G.level (α*ENNReal.ofReal (Route.size R)) M

theorem pair_cost (u : Control G C D R h η δ) (j : -a ≤ T)
    (v : μ ≤ α • FreePin.ref a T R m) (w : ν ≤ α • FreePin.ref a T R n)
    (l : μ univ ≤ M₀) (r : ν univ ≤ M₀)
    (i : invariant (roughInteriorLaw δ T ν))
    (f : Measurable (fun z : RoughPin × ℝ => (F z.1).g z.2))
    (con : Continuous X) (y : Continuous Z) (sp : Branch.Speed Z T D)
    (me : MeasurableSet B)
    (g : ∀ z ∈ B, early δ z.1 ∧ z.1.1 ≤ T ∧ early δ z.2 ∧ z.2.1 ≤ T)
    (q : ∀ z ∈ B, Kept T C δ z → kept G F X Z C D R h η δ z) :
    (μ.prod ν) B ≤ u.cost a α M₀ := by
  have dp := u.rate.δpos
  have hm := missed_meas T C δ
  refine separate me hm ((measure_mono inter_subset_right).trans
    (discard j (zero_lt_one.trans_le u.cap) u.rad dp u.narrow v w l r)) ?_
  have steps (z) (o : z ∈ B \ missed T C δ) := keep u.cap dp (g z o.1) o.2
  have t (z) (o : z ∈ B \ missed T C δ) : z.1.1 ∈ Icc 0 T ∧ z.2.1 ∈ Icc δ (T-δ) :=
    ⟨Icc_subset_Icc dp.le (sub_le_self T dp.le) (steps z o).first,(steps z o).last⟩
  have d : roughInteriorLaw δ T ν ≤ ν := Measure.restrict_le_self
  have p : Data P F Z u.A C D R h η δ u.p₀ u.p₁ u.p₂ (roughInteriorLaw δ T ν)
      (α*ENNReal.ofReal (Route.size R)) M₀ :=
    ⟨i,u.rate,u.rad,u.post,u.small,u.pre,sp,y,f,u.bad,clock_of u.rad (d.trans w),
      (d _).trans r⟩
  have : IsFiniteMeasure (roughInteriorLaw δ T ν) := by unfold roughInteriorLaw; infer_instance
  exact (signed_pair (me.diff hm) v u.rad t).trans (mul_le_mul_right
    (pair_bound p con u.direct_pos u.local_size u.split_pos u.room (me.diff hm)
      (fun z o => q z o.1 (steps z o))) _)


end
end CoulombR12.Jump
