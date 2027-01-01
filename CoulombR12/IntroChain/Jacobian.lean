import CoulombR12.IntroChain.Measurements

/-! Exact Jacobian and the dependence of the third edge at equal times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntroChain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
variable {T s t : ℝ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-- The absolute Jacobian is exactly one at every triple. -/
theorem jacobian (P : Density T) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : Three) :
    ∃ D : Three →L[ℝ] Three, HasFDerivAt (record P s t) D z ∧ |D.det| = 1 := by
  have a := left_mem_Icc.mpr (hs.1.trans hs.2)
  obtain ⟨_,a₁,_⟩ := phase_det P a hs z.1.1
  obtain ⟨_,a₂,d₂⟩ := phase_det P a hs z.1.2
  obtain ⟨_,a₃,d₃⟩ := phase_det P a ht z.2
  obtain ⟨_,a₄,_⟩ := phase_det P a ht z.1.2
  obtain ⟨D,b,db⟩ := triangular z.1 (hasFDerivAt_id (𝕜:=ℝ) z.1.1) a₂ a₁
  obtain ⟨U,c,dc⟩ := triangular z b a₃
    (a₄.comp z.1 (hasFDerivAt_snd (𝕜:=ℝ) (p:=z.1)))
  refine ⟨U,c,?_⟩
  rw [dc,db,abs_mul,abs_mul,d₂,d₃]
  rw [mul_one,mul_one]
  change |LinearMap.det (LinearMap.id : PhasePoint →ₗ[ℝ] PhasePoint)| = 1
  rw [LinearMap.det_id,abs_one]

/-- Third measurement at the same time. The closing difference
has no independent phase volume. -/
theorem triangle (x y z : PhasePoint) : z-x = (z-y) + (y-x) := by abel

/-- At a common time the range lies in a single graph. -/
theorem closing (P : Density T) (s : ℝ) (z : Three) :
    P.move 0 s z.2 - P.move 0 s z.1.1 = (record P s s z).2 + (record P s s z).1.2 :=
  triangle ..

end
end CoulombR12.IntroChain
