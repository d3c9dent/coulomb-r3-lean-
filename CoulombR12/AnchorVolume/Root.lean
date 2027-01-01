import CoulombR12.AnchorVolume.Compact

/-! For fixed new coordinates the old root occupies at most one ball. No measurable choice of its centre is required. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Anchor.Model (smallVelocity smallVelocity_m)
open VelocityTest (area area_fin)
open Restoration (R Rp)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {N M Y Z C H A D L κ ξ ψ ρ η μ χ δ σ ε Q W S u s t r b a T : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V} {i : I}
  {ν : I → Measure RoughPin} {J K₁ K₂ v₀ : ℝ≥0∞}
  {E : Set (Config I × PhasePoint)} {g : (I → RoughPin) × PhasePoint → ℝ≥0∞}
  {p : I → RoughPin} {j : RoughPin} {q : Config I}

structure Localization (i : I) (E : Set (Config I × PhasePoint)) (W Y C b : ℝ) : Prop where
  speed : ∀ q z, (q,z) ∈ E → q.1 i ∈ smallVelocity Y
  box : ∀ q z, (q,z) ∈ unionBalls E b → ‖z‖ ≤ W
  root : ∀ p z, ∃ c, ∀ x, ((p,x),z) ∈ unionBalls E b → ‖x-c‖ ≤ C*b

def restricted (E : Set (Config I × PhasePoint)) (b : ℝ)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) :=
  (admits E b).indicator g

lemma restricted_m [Fintype I] (h : IsCompact E) (mg : Measurable g) (b : ℝ) :
    Measurable (restricted E b g) := mg.indicator (admits_compact h b).measurableSet

lemma Localization.fibre (l : Localization i E W Y C b)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) (p : I → RoughPin) (z : PhasePoint) :
    (∫⁻ x, integrand E b g ((p,x),z)) ≤
      (closedBall (0:PhasePoint) W).indicator
        (fun y => area (C*b)*restricted E b g (p,y)) z := by
  by_cases h : z ∈ closedBall (0:PhasePoint) W
  · rw [indicator_of_mem h]
    obtain ⟨c,hc⟩ := l.root p z
    refine le_trans ?_ (part_integral c (C*b) (restricted E b g (p,z))).le
    refine lintegral_mono fun x => ?_
    dsimp only
    by_cases k : ((p,x),z) ∈ unionBalls E b
    · have m : (p,z) ∈ admits E b := ⟨x,k⟩
      rw [integrand,indicator_of_mem k,part_mem (hc _ k),restricted,indicator_of_mem m]
    rw [integrand,indicator_of_notMem k]
    exact bot_le
  have a (x : PhasePoint) : ((p,x),z) ∉ unionBalls E b :=
    fun k => h (mem_closedBall_zero_iff.mpr (l.box _ _ k))
  simp only [integrand,indicator_of_notMem (a _),lintegral_zero,indicator_of_notMem h,le_refl]

lemma Localization.zero (l : Localization i E W Y C b) (off : q.1 i ∉ smallVelocity Y)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) :
    average E b g q = 0 := by
  have a (x : PhasePoint) : (q,x) ∉ unionBalls E b := by
    rintro ⟨z,k,_⟩
    exact off (l.speed q z k)
  simp only [average,integrand,indicator_of_notMem (a _),lintegral_zero,mul_zero]

variable [Fintype I]

def Sections (i : I) (ν : I → Measure RoughPin)
    (E : Set (Config I × PhasePoint)) (b W Y : ℝ)
    (g : (I → RoughPin) × PhasePoint → ℝ≥0∞) (J : ℝ≥0∞) :=
  ∀ j ∈ smallVelocity Y, ∀ z ∈ closedBall (0:PhasePoint) W,
    (∫⁻ v, restricted E b g (merge i j v,z) ∂rest ν i) ≤ J

end
end CoulombR12.AnchorVolume
