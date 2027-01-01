import CoulombR12.PulseDetails.Local

/-! Explicit constants for the pulse estimates. No dependence on the number of particles, isolation edge, prefix or A₀. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PulseDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages
variable {N k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {T Tbar A₀ L Θ R ℓ H M A β W γ ε s t : ℝ} {I : Set ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

structure Constants (T : ℝ) where
  c : ℝ
  C : ℝ
  Cq : ℝ
  Θ : ℝ
  H : ℝ
  lag : ℝ
  tp : 0 < T
  cp : 0 < c
  Cp : 0 < C
  one : 1 ≤ Cq
  theta : 0 < Θ
  hp : 0 < H
  lp : 0 < lag
  lt : 4*lag < T

namespace Constants
variable (a : Constants T)

def qFactor := a.Cq * (1+Real.log a.Cq)^2
def K₂ := 2 * cost T a.lag a.c 2
def K₃ := cost T a.lag a.c 3
def low := min ((4*a.C^2*a.Cq^2)⁻¹) ((8*a.C^3*a.qFactor)⁻¹)
def high := (a.Cq/a.c)^2 + (2/T)*a.K₂*a.H + a.qFactor*a.K₃*(2+Real.log a.Cq)^2
def lowerD := min ((8*a.C^3)⁻¹) ((4*a.C^2*a.Cq)⁻¹)
def upperD := (a.c^2)⁻¹*a.Cq + a.K₃

def mainTail := ((a.Cq/a.c)^2*(1+a.C*a.Cq)^2)/a.low +
  a.qFactor*(a.c^3)⁻¹*((8*a.C^3)*a.qFactor)
def averaged := (2/T)*a.K₂/a.low
def secondary := a.Cq^2 + a.qFactor*(2+Real.log a.Cq)^2*a.K₃
def density (Tbar : ℝ) :=
  ((a.Cq/a.c)^2/min (Tbar/a.H) (a.c/a.Cq) +
    ((2/T)*a.H/a.c^2+a.qFactor*(a.c^3)⁻¹*(2+Real.log a.Cq)^2))/a.low

theorem factor_pos : 0 < a.qFactor := by
  have h := Real.log_nonneg a.one
  have u := zero_lt_one.trans_le a.one
  unfold qFactor
  positivity

theorem positive (p : 0 < Tbar) :
    0 < a.K₂ ∧ 0 < a.K₃ ∧ 0 < a.low ∧ 0 < a.high ∧
    0 < a.lowerD ∧ 0 < a.upperD ∧ 0 < a.mainTail ∧ 0 < a.averaged ∧
    0 < a.secondary ∧ 0 < a.density Tbar := by
  have t := a.tp
  have c := a.cp
  have C := a.Cp
  have q := zero_lt_one.trans_le a.one
  have h := a.hp
  have f := a.factor_pos
  have l := Real.log_nonneg a.one
  have u : 0 < a.K₂ := mul_pos (by norm_num) (cost_pos _ _ c _)
  have v : 0 < a.K₃ := cost_pos _ _ c _
  have m : 0 < a.low := by unfold low; positivity
  refine ⟨u,v,m,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold high; positivity
  · unfold lowerD; positivity
  · unfold upperD; positivity
  · unfold mainTail; positivity
  · unfold averaged; positivity
  · unfold secondary; positivity
  · unfold density; positivity

end Constants

structure Fits (a : Constants T) (F : Profile P i j) : Prop where
  lower : F.c = a.c
  upper : F.C = a.C
  phase : F.Cq = a.Cq
  stop : F.stop = T
  lag : F.lag = a.lag
  theta : pulseTheta P.N F.p F.Q ≤ a.Θ
  length : F.h ≤ a.H

end
end CoulombR12.PulseDetails
