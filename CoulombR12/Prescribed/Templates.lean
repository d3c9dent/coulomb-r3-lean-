import CoulombR12.Returns.Force
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable measurable L¹ approximation, chosen from the measured datum alone. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Prescribed
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force)
attribute [local irreducible] Density.move Force.go
variable {T P Q D M ρ ε s t r : ℝ} {X : Type*} [MeasurableSpace X]

open TopologicalSpace (denseSeq denseRange_denseSeq)
abbrev L (T : ℝ) := Lp R3 1 (volume.restrict (Icc (0:ℝ) T))

local instance : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

def trial (T : ℝ) (i : ℕ) : Force T :=
  ⟨denseSeq (L T) i,L1.integrable_coeFn _⟩

lemma trial_meas (T : ℝ) (i : ℕ) : Measurable (trial T i).g :=
  (Lp.stronglyMeasurable (denseSeq (L T) i)).measurable

def distance (T : ℝ) (g h : ℝ → R3) := ∫ t in Icc 0 T, ‖g t-h t‖

lemma dense {g : ℝ → R3} (ig : IntegrableOn g (Icc 0 T)) (ep : 0 < ε) :
    ∃ i, distance T g (trial T i).g < ε := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have h : Integrable g μ := ig
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (L T)) (h.toL1 g) ε ep
  rw [dist_eq_norm,L1.norm_eq_integral_norm] at hi
  refine ⟨i,lt_of_eq_of_lt ?_ hi⟩
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (h.toL1 g) (denseSeq (L T) i),h.coeFn_toL1] with t e a
  rw [e,Pi.sub_apply,a]
  rfl

theorem approximate (T : ℝ) (ep : 0 < ε) {f : X → ℝ → R3}
    (m : Measurable (Function.uncurry f)) :
    ∃ idx : X → ℕ, Measurable idx ∧ ∀ x, IntegrableOn (f x) (Icc 0 T) →
      distance T (f x) (trial T (idx x)).g < ε := by
  let a (i : ℕ) (x : X) := distance T (f x) (trial T i).g < ε
  have ma (i : ℕ) : MeasurableSet {x | a i x} := by
    have u := (m.sub ((trial_meas T i).comp measurable_snd)).norm
    exact measurableSet_lt (u.stronglyMeasurable.integral_prod_right'
      (ν:=volume.restrict (Icc 0 T))).measurable measurable_const
  let p (i : ℕ) (x : X) := a i x ∨ ¬∃ j, a j x
  have mp (i : ℕ) : MeasurableSet {x | p i x} := by
    exact (ma i).union (show MeasurableSet {x | ∃ j, a j x} by
      rw [ofPred_exists];exact MeasurableSet.iUnion ma).compl
  have h (x : X) : ∃ i, p i x := by
    by_cases b : ∃ j, a j x
    · obtain ⟨j,l⟩ := b
      exact ⟨j,Or.inl l⟩
    exact ⟨0,Or.inr b⟩
  refine ⟨fun x => Nat.find (h x),Measurable.find (f:=fun i _ => i)
    (fun _ => measurable_const) mp h,fun x j => ?_⟩
  exact (Nat.find_spec (h x)).resolve_right (not_not.mpr (dense j ep))

end
end CoulombR12.Prescribed
