import CoulombR12.PulseDetails.Constants

/-! The three estimates of encounter:physical on the same physical prefix, with the original lower and upper logarithmic weight factors. -/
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

theorem coefficients (h : Fits a F) :
    F.qFactor = a.qFactor ∧ F.K₂ = a.K₂ ∧ F.K₃ = a.K₃ := by
  unfold Profile.qFactor Constants.qFactor Profile.K₂ Profile.K₃ Constants.K₂ Constants.K₃
  rw [h.phase,h.stop,h.lower,h.lag]
  exact ⟨rfl,rfl,rfl⟩

theorem radius_bound (h : Fits a F) : F.p ≤ a.H := by
  have bound := (div_le_iff₀ F.hQ).mp h.length
  exact bound.trans (mul_le_of_le_one_right a.hp.le F.hQ1)

theorem horizon (h : Fits a F) : P.t₁ ≤ T := F.law.st.trans_eq h.stop

theorem weight (h : Fits a F) (hn : 3 ≤ P.N) (ap : 0 < A₀) :
    (A₀ * Real.log P.N)⁻¹*(a.low * F.Dscale) ≤ F.Q * P.totalWeight i j T A₀ ∧
    F.Q * P.totalWeight i j T A₀ ≤ a.high * (Real.log P.N / A₀) * F.Dscale := by
  obtain ⟨f,u,v⟩ := coefficients h
  have l := F.totalWeight_lower a.tp ap hn (horizon h)
  have r := F.totalWeight_upper a.tp ap hn (horizon h) (radius_bound h)
  rw [h.upper,h.phase,f] at l
  rw [h.phase,h.lower,u,f,v] at r
  rw [F.Dscale_eq]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l F.hQ.le)
    unfold Constants.low
    ring
  · refine (mul_le_mul_of_nonneg_left r F.hQ.le).trans_eq ?_
    unfold Constants.high
    ring

theorem physical (h : Fits a F) (hn : 3 ≤ P.N) (ap : 0 < A₀) (tbp : 0 < Tbar) :
    let peak := F.Dscale
    let w := P.totalWeight i j T A₀
    let D := (P.pulseDStarMeasure i j Tbar).real univ
    let I := P.I_int i j (Icc 0 P.t₁)
    ((A₀ * Real.log P.N)⁻¹*(a.low*peak) ≤ F.Q*w ∧
      F.Q*w ≤ a.high*(Real.log P.N/A₀)*peak) ∧
    (a.lowerD*peak ≤ D ∧ D ≤ a.upperD*peak) ∧
    I ≤ a.K₂*F.Q*pulseTheta P.N F.p F.Q := by
  obtain ⟨_,u,v⟩ := coefficients h
  have g := F.DStar_mass tbp
  rw [h.upper,h.phase,h.lower,v] at g
  refine ⟨weight h hn ap,g,F.impulse_moment.1.trans_eq ?_⟩
  rw [u]
  ring

end
end CoulombR12.PulseDetails
