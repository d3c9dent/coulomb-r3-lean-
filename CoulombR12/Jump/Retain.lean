import CoulombR12.Jump.Pins
import CoulombR12.Jump.Discard

/-! Exclusion of two edge windows and clocks within δ, paid against the original independent pin measures. -/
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

def clash (δ : ℝ) := {w : RoughPin × RoughPin | |w.1.1-w.2.1| ≤ δ}

def missed (T C δ : ℝ) := ((excluded T C δ ×ˢ (univ : Set RoughPin)) ∪
    ((univ : Set RoughPin) ×ˢ excluded T C δ)) ∪ clash δ

lemma clash_meas (δ : ℝ) : MeasurableSet (clash δ) :=
  measurableSet_le (measurable_fst.fst.sub measurable_snd.fst).abs measurable_const

lemma missed_meas (T C δ : ℝ) : MeasurableSet (missed T C δ) :=
  (((excluded_meas T C δ).prod MeasurableSet.univ).union
    (MeasurableSet.univ.prod (excluded_meas T C δ))).union (clash_meas δ)

def removal (a T R C δ : ℝ) (α M : ℝ≥0∞) :=
  let k := α * ENNReal.ofReal (loss a T R C * δ)
  k*M + M*k + α*ENNReal.ofReal (Route.size R)*ENNReal.ofReal (2*δ)*M

theorem discard (j : -a ≤ T) (cp : 0 < C) (rp : 0 < R) (dp : 0 < δ) (u : C*δ ≤ 1)
    (v : μ ≤ α • FreePin.ref a T R m) (w : ν ≤ α • FreePin.ref a T R n)
    (l : μ univ ≤ M₀) (r : ν univ ≤ M₀) :
    (μ.prod ν) (missed T C δ) ≤ removal a T R C δ α M₀ := by
  have h := clock_of rp v
  refine (measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans ?_) ?_)
  · rw [Measure.prod_prod,Measure.prod_prod]
    exact add_le_add (mul_le_mul' (excluded_cost v j cp rp dp u) r)
      (mul_le_mul' l (excluded_cost w j cp rp dp u))
  refine (Fork.cols (clash_meas δ) MeasurableSet.univ (fun _ _ => trivial) ?_).trans
    (mul_le_mul_right r _)
  intro y _
  have g := h.cost (S:=Icc (y.1-δ) (y.1+δ)) measurableSet_Icc
  rw [Real.volume_Icc,show y.1+δ-(y.1-δ) = 2*δ by ring] at g
  refine (measure_mono ?_).trans g
  intro p o
  change |p.1-y.1| ≤ δ at o
  rw [abs_le] at o
  exact ⟨by linarith [o.1],by linarith [o.2]⟩

structure Kept (T C δ : ℝ) (w : RoughPin × RoughPin) : Prop where
  first : w.1.1 ∈ Icc δ (T-δ)
  last : w.2.1 ∈ Icc δ (T-δ)
  u : C*δ ≤ ‖w.1.2.2‖
  v : C*δ ≤ ‖w.2.2.2‖
  apart : δ ≤ |w.1.1-w.2.1|

theorem keep (cp : 1 ≤ C) (dp : 0 < δ) {w : RoughPin × RoughPin}
    (e : early δ w.1 ∧ w.1.1 ≤ T ∧ early δ w.2 ∧ w.2.1 ≤ T) (h : w ∉ missed T C δ) :
    Kept T C δ w := by
  obtain ⟨g,b⟩ := retained cp dp e.1 e.2.1 (fun i => h (.inl (.inl ⟨i,trivial⟩)))
  obtain ⟨j,c⟩ := retained cp dp e.2.2.1 e.2.2.2 (fun i => h (.inl (.inr ⟨trivial,i⟩)))
  exact ⟨g,j,b,c,le_of_not_ge (fun i => h (.inr i))⟩


end
end CoulombR12.Jump
