import CoulombR12.MixedPins.Local

/-! Fix the weak clocks and use the mark and velocity bounds in the same ordered integral. -/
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
open Inflate (major estimate major_meas Sections)
variable {cost : ℝ≥0∞}

/-- Project a single mark on a fibre with the unmarked clocks held fixed. -/
def marked (E : Set (I → RoughPin)) (tag : I → Prop) (s : Finset I)
    (j : I) (p : I → RoughPin) (ν : Measure RoughPin) (cost : ℝ≥0∞) :=
  ν ((fun q => q j) '' fibre E tag s p) ≤ cost

lemma tag_bound (sub : s ⊆ S) (u : tag j) (p : I → RoughPin)
    (e : w j = fun _ => 1)
    (m : marked E tag s j (fixed (put tag S a T) t p) (ν j) cost) :
    bound (fixed (put tag S a T) t ⁻¹' E) s j p (w j ∘ fixed (put tag S a T) t)
      (inside tag ν R ρ j) cost := by
  rw [e,inside,ite_eq_left u]
  apply by_area (ν:=ν)
  apply le_trans _ m
  apply measure_mono
  rintro _ ⟨q,h,l,rfl⟩
  exact ⟨_,⟨h,agree sub l⟩,by simp [fixed,put,u]⟩

def test (tag : I → Prop) (e l : ℝ≥0∞) (i : I) := if tag i then e else l

structure Charges (E : Set (I → RoughPin)) (S : Finset I) (rank : I → ℕ)
    (tag : I → Prop) (w : I → (I → RoughPin) → ℝ≥0∞) (ν : I → Measure RoughPin)
    (cost : ℝ≥0∞) (a T K N ζ C : ℝ) : Prop where
  plain : ∀ i ∈ S, tag i → w i = fun _ => 1
  marks : ∀ s ⊆ S, ∀ i ∈ s, (∀ j ∈ s, rank i ≤ rank j) →
    tag i → ∀ p, marked E tag s i p (ν i) cost
  weak : ∀ s ⊆ S, ∀ i ∈ s, (∀ j ∈ s, rank i ≤ rank j) →
    ¬tag i → ∀ p, localGap E tag s i p (w i) a T K N ζ C

theorem simultaneous [∀ i, IsProbabilityMeasure (ρ i)]
    (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R) (time : -a ≤ T)
    (b : Charges E S rank tag w ν cost a T K N ζ C) (t : I → ℝ) :
    Bounds (fixed (put tag S a T) t ⁻¹' E) S rank (fun i => w i ∘ fixed (put tag S a T) t)
      (inside tag ν R ρ) (test tag cost (ENNReal.ofReal (estimate N ζ K C))) := by
  intro s sub i h r p
  unfold test
  split
  next y => exact tag_bound sub y p (b.plain i (sub h) y) (b.marks s sub i h r y _)
  next y => exact weak_bound hp kp cp rp time sub h y p (b.weak s sub i h r y _)

end
end CoulombR12.MixedPins
