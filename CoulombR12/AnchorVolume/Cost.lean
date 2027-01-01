import CoulombR12.AnchorVolume.Root

/-! Tonelli with a uniform bound on the union of witnesses at the fixed initialization, followed by exact six-dimensional volume cancellation. -/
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

lemma cancel (cn : 0 ≤ C) (bp : 0 < b) (W : ℝ) (J : ℝ≥0∞) :
    (area b)⁻¹ * (area W * (area (C*b) * J)) =
      area W * ENNReal.ofReal C^6 * J := by
  rw [area_scale cn bp.le]
  calc
    _ = (area b)⁻¹ * (area b * (area W * ENNReal.ofReal C^6 * J)) := by ac_rfl
    _ = _ := ENNReal.inv_mul_cancel_left (area_pos bp).ne' (area_fin b)

variable [Fintype I] [∀ j, IsFiniteMeasure (ν j)]

lemma section_bound (h : IsCompact E) (mg : Measurable g) (cn : 0 ≤ C)
    (bp : 0 < b) (l : Localization i E W Y C b)
    (price : Sections i ν E b W Y g J) (hj : j ∈ smallVelocity Y) :
    (∫⁻ p, ∫⁻ z, average E b g (merge i j p,z) ∂volume ∂rest ν i) ≤
        area W * ENNReal.ofReal C^6 * J := by
  refine le_trans ?_ (cancel cn bp W J).le
  refine exchange (μ:=rest ν i) (ρ₁:=volume) (σ:=(volume : Measure PhasePoint))
    (τ:=(area b)⁻¹) (c:=area (C*b)) (F:=fun p => restricted E b g (merge i j p.1,p.2))
    (G₀':=fun q => integrand E b g ((merge i j q.1.1,q.1.2),q.2))
    (E:=closedBall 0 W) ?_ ?_ measurableSet_closedBall
    (fun p z => l.fibre g (merge i j p) z) (price j hj)
  · exact (integrand_m h mg b).comp
      (((merge_m measurable_const measurable_fst.fst).prodMk measurable_fst.snd).prodMk
        measurable_snd)
  exact (restricted_m h mg b).comp ((merge_m measurable_const measurable_fst).prodMk measurable_snd)

theorem cost (h : IsCompact E) (mg : Measurable g) (cn : 0 ≤ C)
    (bp : 0 < b) (l : Localization i E W Y C b)
    (price : Sections i ν E b W Y g J) (velocity : ν i (smallVelocity Y) ≤ K₁) :
    (∫⁻ q, average E b g q ∂(Measure.pi ν).prod volume) ≤
      K₁ * (area W * ENNReal.ofReal C^6 * J) := by
  rw [split_integral (average_m h mg b) i]
  refine le_trans ?_ (mul_le_mul' velocity le_rfl)
  rw [mul_comm (ν i _),←setLIntegral_const,←lintegral_indicator (smallVelocity_m _)]
  refine lintegral_mono fun j => ?_
  dsimp only
  by_cases hj : j ∈ smallVelocity Y
  · rw [indicator_of_mem hj]
    exact section_bound h mg cn bp l price hj
  have z (p : PinsLeft i) (u : PhasePoint) : average E b g (merge i j p,u) = 0 :=
    l.zero (by simpa only [merge_same] using hj) g
  simp only [z,lintegral_zero,indicator_of_notMem hj,le_refl]

end
end CoulombR12.AnchorVolume
