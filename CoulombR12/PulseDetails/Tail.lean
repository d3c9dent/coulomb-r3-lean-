import CoulombR12.PulseDetails.Physical

/-! At any secondary peak the extra cost is proportional to L/A₀. The other two coefficients and the density factor are fixed independently of A₀. -/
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

variable {a : Constants T}

theorem first_moment (h : Fits a F) :
    (∫ t in Icc (0:ℝ) P.t₁, |t-F.tau|/(P.N*P.r i j t^3)) ≤
      (a.c^3)⁻¹*pulseTheta P.N F.p F.Q + T*a.K₃*F.ss := by
  have g := F.impulse_moment.2
  rwa [h.lower,h.stop,(coefficients h).2.2] at g

theorem tail (h : Fits a F) (hn : 3 ≤ P.N) (ap : 0 < A₀) (tbp : 0 < Tbar) (hm : 1 ≤ M) :
    let w := P.totalWeight i j T A₀
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M * F.h < |t - F.tau|} ≤
      a.mainTail*(M^2)⁻¹*w + a.averaged*Real.log P.N*F.p*F.Q*w +
      (a.secondary/A₀)*Real.log P.N*F.ss/F.Q := by
  obtain ⟨f,u,v⟩ := coefficients h
  have b := F.weightMeasure_tail a.tp tbp ap hn (horizon h) hm
  have r := Angles.excess_bound (F:=F) hn ap
  rw [h.phase,f,v] at r
  rw [h.phase,h.lower,h.upper,f,u] at b
  refine b.trans (add_le_add (le_of_eq ?_) r)
  unfold Constants.mainTail Constants.averaged Constants.low
  rw [add_mul, ←mul_assoc _ F.p F.Q]

theorem density (h : Fits a F) (hn : 3 ≤ P.N) (ap : 0 < A₀) (tbp : 0 < Tbar) :
    P.pulseWeightMeasure i j T Tbar A₀ ≤
      ENNReal.ofReal (a.density Tbar * (Real.log P.N)^2 * (P.totalWeight i j T A₀/F.h)) • volume := by
  have b := F.weightMeasure_density_upper a.tp tbp ap hn (horizon h) h.length
  rw [h.phase,h.lower,h.upper,(coefficients h).1] at b
  exact b

theorem cellmass (h : Fits a F) (an : 0 ≤ A) (m : MeasurableSet I) (sub : I ⊆ Icc 0 P.t₁)
    (cap : ∀ t ∈ I, height P.N F.Q (P.r i j) t ≤ A) :
    (∫ t in I, (P.N*P.r i j t^3)⁻¹) ≤ a.K₃*A ∧
    (∫ t in I, (P.N*P.r i j t^2)⁻¹) ≤ a.K₂*Passages.radius P.N F.Q*Real.sqrt A ∧
    ∀ t ∈ I, (P.r i j t)⁻¹ ≤ Real.sqrt (P.N*F.Q*A) := by
  rw [←(coefficients h).2.1,←(coefficients h).2.2]
  exact F.law.cellmass an m sub cap

end
end CoulombR12.PulseDetails
