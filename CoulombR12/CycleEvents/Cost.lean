import CoulombR12.CycleEvents.Witness

/-! Uniform bound over every observation and every enlarged block restriction. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleEvents
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Passages.Angles
open Returns (Weights)
open Initial (background)
open CommonStop (Study)
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR3.Section3.Stop (Decay)
variable {n : ℕ} {a σ e : ℝ} {F : FlowData a σ} {W : Weights}
    {X : Set (State n)} (s : Study F W e)
set_option maxRecDepth 4096

/-- The common stopping observation, chosen on the initial good sets. -/
abbrev Stops := ∀ n : ℕ, 3 ≤ n → s.Obs (s.domain n)

theorem has_stops : Nonempty (Stops s) :=
  ⟨fun n hn => (s.observer (n:=n) hn).some⟩

/-- An arbitrary extra test on the enlarged block. It can depend on
the sample, every initial label and every prefix trajectory. -/
abbrev Restriction := ∀ {n : ℕ}, s.Obs (s.domain n) → s.domain n → Block n → Prop

def probability (o : Stops s) (u : Restriction s) (n : ℕ) : ℝ≥0∞ :=
  if hn : 3 ≤ n then
    Study.measureTest F (fun x : s.domain n =>
      ∃ A : Block n, Witness s (o n hn) x A ∧ u (o n hn) x A)
  else 0

theorem uniform :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, ∀ (o : Stops s) (u : Restriction s),
      probability s o u n ≤ ENNReal.ofReal (C * (n:ℝ)^(-d)) := by
  obtain ⟨_,_,C,d,cp,dp,_,fee⟩ := s.conclusions
  refine ⟨C,d,cp,dp,?_⟩
  filter_upwards [fee,eventually_ge_atTop 3] with n b hn o u
  rw [probability,dite_eq_left hn]
  refine le_trans ?_ (b (o n hn) le_rfl).2.cycle
  apply measure_mono
  apply image_mono
  rintro x ⟨A,h,_⟩
  exact cycle_of_witness s h

theorem estimate (o : Stops s) (u : Restriction s) :
    Decay (probability s o u) ∧ Tendsto (probability s o u) atTop (𝓝 0) := by
  obtain ⟨C,d,cp,dp,b⟩ := uniform s
  have h : Decay (probability s o u) := ⟨C,d,cp,dp,b.mono fun _ k => k o u⟩
  exact ⟨h,h.limit⟩

end
end CoulombR12.CycleEvents
