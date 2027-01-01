import CoulombR12.PlainJump.Frame

/-! Undoing a negative-date shear gives the correct radius and relative speed bounds even where the velocity scale is clipped. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainJump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}

open PinMoment (pin)
open TreeVolume (pre spanR)
variable {y : PhasePoint × RoughPin} (fr : Frame F S w cal₀ A₁ Λ d M τ q h e y)

include fr in
lemma Frame.box (dt : y.2.1 ∈ Icc s t) :
    OrdinaryCost.Box (spanR F.base w.β) (size cal₀ w M * scaleP n q h)
      (size cal₀ w M * q) s t y := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have b : f.Q ∈ Icc q (2*q) := by rw [m.speed];exact fr.speed
  have l := JumpReading.dyadic P.hN fr.qp fr.hp b
    (show f.Dscale ∈ Icc h (2*h) by rw [JumpTest.height m]; exact fr.height)
  rw [←f.relations.1] at l
  refine ⟨by rw [fr.root]; exact fr.raw.root,dt,?_,?_⟩
  · rw [←fr.reg.size,(JumpReading.scale_eq fr.relative).1]
    exact (fr.close m).trans
      (mul_le_mul (le_max_left ..) l.2 f.p_pos.le (size_pos ..).le)
  have a := (f.hq _ fr.stamp).2
  rw [m.ratio] at a
  let R := CoreEstimate.range F.base w.β
  have rp : 1 ≤ R := CoreEstimate.range_one _ _
  have zp : 0 ≤ R := zero_le_one.trans rp
  have raw : CoreEstimate.raw P e (pin y.2.1) ≤ R := CoreEstimate.raw_bound fr.raw
  have coeff : CoreEstimate.raw P e (pin y.2.1) ≤
      R * P.qScale e.left e.right (pin y.2.1) := by
    change _ ≤ R * min 1 (CoreEstimate.raw P e (pin y.2.1))
    rw [mul_min_of_nonneg _ _ zp,mul_one]
    exact le_min raw (le_mul_of_one_le_left
      (by unfold CoreEstimate.raw GroupSystem.r; positivity) rp)
  have u : ‖(pre y.2).2.2‖ = ‖P.vRel e.left e.right (pin y.2.1)‖ := by
    rw [fr.relative,Prod.snd_sub]
    exact norm_sub_rev _ _
  rw [u]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) fr.qp.le)
  refine le_trans ?_ (coeff.trans ((mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left b.2 (zero_le_one.trans cal₀.cq))) zp).trans_eq
      (by unfold R; ring)))
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end
end CoulombR12.PlainJump
