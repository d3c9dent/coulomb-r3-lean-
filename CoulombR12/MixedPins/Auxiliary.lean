import CoulombR12.MixedPins.Total
import CoulombR12.Inflate.Reference

/-! Condition on ordinary times, leaving the tagged time and translation in a single measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {I : Type} [DecidableEq I] {tag : I → Prop} {i j : I} {s S : Finset I}
    {ν : I → Measure RoughPin} {ρ : I → Measure R3}
    {a T R D K N ζ L C : ℝ} {t : I → ℝ} {p q : I → RoughPin}
    {w : I → (I → RoughPin) → ℝ≥0∞} {rank : I → ℕ}
    {f : (I → RoughPin) → ℝ≥0∞} {E : Set (I → RoughPin)} {z : ℝ≥0∞}

def clock (tag : I → Prop) (a T D : ℝ) (i : I) : Measure ℝ :=
  if tag i then Measure.dirac 0
  else ENNReal.ofReal D • volume.restrict (Icc (-a) T)

def inside (tag : I → Prop) (ν : I → Measure RoughPin) (R : ℝ) (ρ : I → Measure R3)
    (i : I) : Measure RoughPin :=
  if tag i then ν i
  else (Measure.dirac 0).prod ((ρ i).prod (roughPinVelocityLaw R))

def clamp (a T t : ℝ) := max (-a) (min t T)

def put (tag : I → Prop) (S : Finset I) (a T : ℝ) (i : I) (u : ℝ × RoughPin) :=
  if i ∈ S ∧ ¬tag i then (clamp a T u.1,u.2.2) else u.2

omit [DecidableEq I] in
instance clock_fin (tag : I → Prop) (a T D : ℝ) (i : I) : IsFiniteMeasure (clock tag a T D i) := by
  unfold clock
  split
  · infer_instance
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

omit [DecidableEq I] in
lemma inner_sigma [∀ i, SigmaFinite (ν i)] [∀ i, IsProbabilityMeasure (ρ i)]
    (rp : 0 < R) (tag : I → Prop) (i : I) : SigmaFinite (inside tag ν R ρ i) := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  unfold inside
  split <;> infer_instance

lemma put_meas (tag : I → Prop) (S : Finset I) (a T : ℝ) (i : I) :
    Measurable (put tag S a T i) := by
  unfold put
  by_cases u : i ∈ S ∧ ¬tag i
  · simp only [ite_eq_left u,clamp]
    fun_prop
  simp only [ite_eq_right u]
  exact measurable_snd

lemma fixed_out (tag : I → Prop) (a T : ℝ) (t : I → ℝ) (h : equal S p q) :
    equal S p (fixed (put tag S a T) t q) := by
  intro i m
  simp [fixed,put,m,h i m]


end
end CoulombR12.MixedPins
