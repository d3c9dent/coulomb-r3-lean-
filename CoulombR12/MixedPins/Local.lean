import CoulombR12.MixedPins.Lift

/-! Use a uniform velocity majorant only on sections admitting an extension. -/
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

def agrees (tag : I → Prop) (s : Finset I) (p q : I → RoughPin) :=
  equal s p q ∧ ∀ j, ¬tag j → (q j).1 = (p j).1

def fibre (E : Set (I → RoughPin)) (tag : I → Prop) (s : Finset I) (p : I → RoughPin) :=
  {q ∈ E | agrees tag s p q}

/-- All integrable data of a weak edge are obtained with its measuring time
held fixed, even when the times of projected marks vary. -/
def localGap (E : Set (I → RoughPin)) (tag : I → Prop) (s : Finset I)
    (j : I) (p : I → RoughPin) (w : (I → RoughPin) → ℝ≥0∞) (a T K N ζ C : ℝ) :=
  (fibre E tag s p).Nonempty → ∃ g : RoughPin → ℝ, Measurable g ∧ Sections a T K g ∧
    ∀ q ∈ fibre E tag s p, w q ≤ major N ζ C (g (q j))

omit [DecidableEq I] in
lemma local_cost (ρ : Measure R3) [IsProbabilityMeasure ρ] {g : RoughPin → ℝ}
    (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R)
    (m : Measurable g) (h : Sections a T K g) (ζ : ℝ) {u : ℝ} (y : u ∈ Icc (-a) T) :
    (∫⁻ v : RoughPin, major N ζ C (g (u,v.2)) ∂(Measure.dirac 0).prod
      (ρ.prod (roughPinVelocityLaw R))) ≤ ENNReal.ofReal (estimate N ζ K C) := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw R) :=
    ⟨(roughPinVelocityLaw_total rp).trans_lt ENNReal.ofReal_lt_top⟩
  have a : Measurable (fun v : RoughPin => major N ζ C (g (u,v.2))) :=
    ((major_meas ..).comp m).comp (measurable_const.prodMk measurable_snd)
  rw [lintegral_prod _ a.aemeasurable,lintegral_dirac]
  exact Inflate.phase hp kp cp rp m h ζ ρ u y

lemma agree (sub : s ⊆ S) (b : equal s p q) :
    agrees tag s (fixed (put tag S a T) t p) (fixed (put tag S a T) t q) := by
  refine ⟨fun i k => by simp only [fixed,b i k],?_⟩
  intro i g
  by_cases m : i ∈ s
  · simp [fixed,put,sub m,g]
  simp only [fixed,b i m]

lemma weak_bound [∀ i, IsProbabilityMeasure (ρ i)]
    (hp : 0 < N) (kp : 0 < K) (cp : 0 < C) (rp : 0 < R) (time : -a ≤ T)
    (sub : s ⊆ S) (m : j ∈ s) (o : ¬tag j) (p : I → RoughPin)
    (b : localGap E tag s j (fixed (put tag S a T) t p) (w j) a T K N ζ C) :
    bound (fixed (put tag S a T) t ⁻¹' E) s j p (w j ∘ fixed (put tag S a T) t)
      (inside tag ν R ρ j) (ENNReal.ofReal (estimate N ζ K C)) := by
  by_cases z : (fibre E tag s (fixed (put tag S a T) t p)).Nonempty
  · obtain ⟨g,mg,u,h⟩ := b z
    let x := clamp a T (t j)
    have y : x ∈ Icc (-a) T := ⟨le_max_left ..,max_le time (min_le_right ..)⟩
    refine ⟨fun v => major N ζ C (g (x,v.2)),
      ((major_meas ..).comp mg).comp (measurable_const.prodMk measurable_snd),?_,?_⟩
    · rw [inside,ite_eq_right o]
      exact local_cost _ hp kp cp rp mg u ζ y
    intro q e eq
    have a := h _ ⟨e,agree sub eq⟩
    simpa only [Function.comp_apply,fixed,put,sub m,o,not_false_eq_true,and_self,
      ↓reduceIte,x] using a
  refine ⟨fun _ => 0,measurable_const,by simp,fun q e l => ?_⟩
  exact (z ⟨_,e,agree sub l⟩).elim

end
end CoulombR12.MixedPins
