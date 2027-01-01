import CoulombR12.RetainedForce.Test

/-! One common measurable prescribed acceleration for all pins and both available half-cores. Neither the observing history nor the random stop is an input. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open Prescribed (Point)
open KeplerVolume (state)
open CoulombR3.Section3 Section2.Particles Diagonal Orbit

theorem law (N T c p q : ℝ) :
    ∃ F : Point × ℝ → R3, Measurable F ∧
      ∀ K : KeplerSolution, K.T = T → K.N = N → ∀ s ∈ Icc 0 K.T, ∀ t : ℝ,
        F ((s,state K s),t) = force K s c p q t := by
  obtain ⟨f,m,l⟩ := Prescribed.limit N
  refine ⟨(test f T c p q).indicator (fun x => N⁻¹ • coulombK (f x).1),
    ((measurable_const (a:=N⁻¹)).smul (measurable_coulombK.comp m.fst)).indicator
      (measurable_test m T c p q),?_⟩
  intro K e z s hs t
  have u := l K z s hs
  have h := test_iff (c:=c) (p:=p) (q:=q) (t:=t) e u hs
  by_cases v : t ∈ keep K s c p q
  · rw [indicator_of_mem (h.mpr v),at_date v,u _ (kept v).1,z]
    rfl
  rw [indicator_of_notMem (mt h.mp v),force,indicator_of_notMem v]

end
end CoulombR12.RetainedForce
