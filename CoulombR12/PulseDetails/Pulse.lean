import CoulombR12.PulseDetails.Tail

/-! All mass, cell, peak and time-tail assertions on one and the same pair. Supremum on an empty set of separated pairs is zero. -/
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

structure Pulse (a : Constants T) (F : Profile P i j) : Prop where
  control : Fits a F
  initial : F.Q = P.qScale i j 0
  earliest : F.tau ∈ Icc 0 P.t₁ ∧ (∀ t ∈ Icc 0 P.t₁, F.p ≤ P.r i j t) ∧
    ∀ t ∈ Icc 0 P.t₁, P.r i j t ≤ F.p → F.tau ≤ t
  scales : F.p = Passages.radius P.N F.Q / Real.sqrt F.Dscale ∧
    F.h = (Real.sqrt (effective P.N F.Q * F.Dscale))⁻¹ ∧
    pulseTheta P.N F.p F.Q = Real.sqrt (F.Dscale/effective P.N F.Q) ∧
    F.Dscale ≤ a.Θ^2*effective P.N F.Q
  main : ∀ t ∈ Icc 0 P.t₁, height P.N F.Q (P.r i j) t ≤ F.Dscale
  other : F.ss = second P.N F.Q (P.r i j) P.t₁ a.lag
  speed : ∀ t ∈ Icc 0 P.t₁, F.Q/a.Cq ≤ P.qScale i j t ∧ P.qScale i j t ≤ a.Cq*F.Q
  segments : ∀ I : Set ℝ, I ⊆ Icc 0 P.t₁ → IsCompact I → I.Nonempty →
    (∀ u ∈ I, ∀ t ∈ I, |t-u| ≤ 4*a.lag) →
    ∃ u ∈ I, (∀ t ∈ I, P.r i j u ≤ P.r i j t) ∧
      (∀ t ∈ I, P.r i j t ≤ P.r i j u → u ≤ t) ∧
      (P.N*P.r i j u*F.Q^2)⁻¹ ≤ a.Θ ∧
      ∀ t ∈ I, a.c*(P.r i j u + F.Q*|t-u|) ≤ P.r i j t ∧
        P.r i j t ≤ a.C*(P.r i j u + F.Q*|t-u|)
  cells : ∀ A : ℝ, 0 ≤ A → ∀ I : Set ℝ, MeasurableSet I → I ⊆ Icc 0 P.t₁ →
    (∀ t ∈ I, height P.N F.Q (P.r i j) t ≤ A) →
      (∫ t in I, (P.N*P.r i j t^3)⁻¹) ≤ a.K₃*A ∧
      (∫ t in I, (P.N*P.r i j t^2)⁻¹) ≤ a.K₂*Passages.radius P.N F.Q*Real.sqrt A ∧
      ∀ t ∈ I, (P.r i j t)⁻¹ ≤ Real.sqrt (P.N*F.Q*A)
  masses : ∀ A₀ : ℝ, 0 < A₀ → ∀ Tbar : ℝ, 0 < Tbar →
    let w := P.totalWeight i j T A₀
    let D := (P.pulseDStarMeasure i j Tbar).real univ
    ((A₀*Real.log P.N)⁻¹*(a.low*F.Dscale) ≤ F.Q*w ∧
      F.Q*w ≤ a.high*(Real.log P.N/A₀)*F.Dscale) ∧
    (a.lowerD*F.Dscale ≤ D ∧ D ≤ a.upperD*F.Dscale) ∧
    P.I_int i j (Icc 0 P.t₁) ≤ a.K₂*F.Q*pulseTheta P.N F.p F.Q
  moment : (∫ t in Icc (0:ℝ) P.t₁, |t-F.tau|/(P.N*P.r i j t^3)) ≤
    (a.c^3)⁻¹*pulseTheta P.N F.p F.Q + T*a.K₃*F.ss
  tails : ∀ A₀ : ℝ, 0 < A₀ → ∀ Tbar : ℝ, 0 < Tbar → ∀ M : ℝ, 1 ≤ M →
    let w := P.totalWeight i j T A₀
    (P.pulseWeightMeasure i j T Tbar A₀).real {t | M*F.h < |t-F.tau|} ≤
      a.mainTail*(M^2)⁻¹*w + a.averaged*Real.log P.N*F.p*F.Q*w +
      (a.secondary/A₀)*Real.log P.N*F.ss/F.Q
  dominated : ∀ A₀ : ℝ, 0 < A₀ → ∀ Tbar : ℝ, 0 < Tbar →
    P.pulseWeightMeasure i j T Tbar A₀ ≤
      ENNReal.ofReal (a.density Tbar * (Real.log P.N)^2 * (P.totalWeight i j T A₀/F.h)) • volume

theorem combine {a : Constants T} (h : Fits a F) (hn : 3 ≤ P.N) (z : F.Q = P.qScale i j 0) :
    Pulse a F := by
  refine ⟨h,z,first_spec F.law.time F.law.cont,
    ⟨F.relations.1,F.relations.2.1,F.relations.2.2,F.deflection h.theta⟩,
    fun _ ht => F.law.maximum ht,?_,?_,?_,fun _ an _ m sub => cellmass h an m sub,
    fun _ ap _ tbp => physical h hn ap tbp,first_moment h,
    fun _ ap _ tbp _ hm => tail h hn ap tbp hm,fun _ ap _ tbp => density h hn ap tbp⟩
  · rw [←h.lag]
    rfl
  · rw [←h.phase]
    exact F.hq
  · rw [←h.lag,←h.lower,←h.upper]
    exact fun _ sub ci ne sh => local_profile F h.theta sub ci ne sh

end
end CoulombR12.PulseDetails
