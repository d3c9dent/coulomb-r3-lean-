import CoulombR12.Inflate.Ordered
import CoulombR12.Inflate.Changed

/-! Integrable majorant conditional on the root and on every pin outside the changed set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}
variable {I : Type} [DecidableEq I] {s : Finset I}
    {ν : I → Measure RoughPin} {rank : I → ℕ} {g : I → (I → RoughPin) → ℝ}

structure Geometry (a T K : ℝ) (rank : I → ℕ) (s : Finset I)
    (g : I → (I → RoughPin) → ℝ) : Prop where
  measurable : ∀ i ∈ s, Measurable (g i)
  past : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → rank i ≤ rank j →
    ∀ p x, g i (update p j x) = g i p
  sections : ∀ i ∈ s, ∀ p, Sections a T K (fun x => g i (update p i x))

def envelope (N ζ C : ℝ) (g : I → (I → RoughPin) → ℝ)
    (i : I) (p : I → RoughPin) := major N ζ C (g i p)

def Controls (a T R D N : ℝ) (ν : I → Measure RoughPin) (s : Finset I) :=
  ∀ i ∈ s, ∃ m : Measure R3, IsProbabilityMeasure m ∧
    ν i ≤ ENNReal.ofReal (D * Real.log N^3) • FreePin.ref a T R m

theorem ordered (hn : 3 ≤ N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    (dp : 0 ≤ D) (h : Geometry a T K rank s g) (z : Controls a T R D N ν s)
    (pay : cost N D T a ζ K C ≤ 1/(L*blockCount N)) :
    Ordered ν rank s (envelope N ζ C g) (fun _ => price N L) := by
  refine ⟨fun i j => (major_meas ..).comp (h.measurable i j),?_,?_⟩
  · intro i hi j hj ne v p x
    exact congrArg (major N ζ C) (h.past i hi j hj ne v p x)
  intro i hi p
  obtain ⟨μ,b,v⟩ := z i hi
  exact fixed (by linarith) kp cp rp dp (one_lt_log_of_three_le hn).le
    ((h.measurable i hi).comp (measurable_update p)) (h.sections i hi p) v pay

theorem simultaneous (zp : 0 < ζ) (dp : 0 ≤ D) (tp : 0 ≤ T) (ap : 0 ≤ a)
    (xp : 1 ≤ L) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R) :
    ∀ᶠ N : ℝ in atTop, ∀ {I : Type} [DecidableEq I] {s : Finset I}
      {ν : I → Measure RoughPin} [∀ i, SigmaFinite (ν i)] {rank : I → ℕ}
      {g : I → (I → RoughPin) → ℝ}, Geometry a T K rank s g → Controls a T R D N ν s →
    ∀ p, lmarginal ν s (product s (envelope N ζ C g)) p ≤ price N L ^ s.card ∧
      price N L ^ s.card ≤ 1 := by
  filter_upwards [eventually_ge_atTop (3:ℝ),room zp dp tp ap xp K C]
    with N hn pay I _ s ν _ rank g h z p
  exact ⟨by simpa only [Finset.prod_const] using (ordered hn kp cp rp dp h z pay).integrate p,
    pow_le_one₀ bot_le (price_le hn xp)⟩

end
end CoulombR12.Inflate
