import CoulombR12.Jump.Margin
import CoulombR12.Jump.Scale

/-! A single family of parameters feeds the time, rotation and launch bounds at the exact paper exponents. -/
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
variable {M₁ L₁ q₁ : ℝ}

def Compatible (G : Gate P) (N : ℝ) :=
  G.level = N^testExp ∧ N^freeExp + G.drift ≤ G.radius

def Fits (P : Density T) (a C D R L M q N : ℝ) :=
  Scale P C D N ∧ ∀ G : Gate P, Compatible G N →
    ∃ u : Control G C D R (duration N) (width C N) (roughDelta N),
      u.cost a (Route.major L q N) (ENNReal.ofReal M)*ENNReal.ofReal M^300 ≤
      ENNReal.ofReal (Route.gain N)

theorem fits (P : Density T) (tn : 0 ≤ T) (cp : 1 ≤ C) (dn : 0 ≤ D)
    (rp : 0 < R) (ln : 0 ≤ L₁) (a M₁ q₁ : ℝ) :
    ∀ᶠ N : ℝ in atTop, Fits P a C D R L₁ M₁ q₁ N := by
  obtain ⟨A,_,b⟩ := Fork.bad_length P tn
  filter_upwards [scales P tn cp dn,budget P a A C D R M₁ q₁ ln] with N s h
  have v := zero_lt_one.trans s.one
  have p : N^freeExp ≤ roughDelta N :=
    Real.rpow_le_rpow_of_exponent_le s.one.le (by norm_num [freeExp])
  refine ⟨s,?_⟩
  intro G g
  let u : Control G C D R (duration N) (width C N) (roughDelta N) :=
    ⟨A,N^snapExp,N^freeExp,N^jumpExp,Route.gain N,s.rates,cp,s.small,rp,
      Real.rpow_pos_of_pos v _,s.narrow,Real.rpow_pos_of_pos v _,Real.rpow_pos_of_pos v _,
      p,Route.gain_pos v,g.2,b⟩
  refine ⟨u,?_⟩
  rw [Control.cost,g.1]
  exact h


end
end CoulombR12.Jump
