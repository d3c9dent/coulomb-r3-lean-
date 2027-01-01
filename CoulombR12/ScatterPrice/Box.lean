import CoulombR12.ScatterPrice.Data
import CoulombR12.OrdinaryCost.Box

/-! Box bounds and the relative displacement for a negative physical pin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}

def width (cal : Calibration B) (β M : ℝ) :=
  max (center cal M) (2*(CoreEstimate.range B β * cal.Cq))

lemma width_pos (cal : Calibration B) (β M : ℝ) : 0 < width cal β M :=
  (zero_lt_one.trans_le (center_one cal M)).trans_le (le_max_left ..)

variable (d : Data F S cal₀ w A₁ M q h r D f y₀)
include d

theorem Data.box (qp : 0 < q) (hp : 0 < h) (time : y₀.2.1 ∈ Icc s t) :
    OrdinaryCost.Box (spanR F.base w.β) (width cal₀ w.β M*scaleP n q h)
      (width cal₀ w.β M*q) s t y₀ := by
  refine ⟨by rw [d.root];exact d.ranges.root,time,?_,?_⟩
  · have np := P.hN
    rw [d.number] at np
    exact (d.min_shift qp hp).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (PinDensity.scale_pos np qp hp).le)
  have a := (f.hq _ d.date).2
  rw [d.ratio] at a
  let R := CoreEstimate.range F.base w.β
  have rp : 1 ≤ R := CoreEstimate.range_one _ _
  have zp : 0 ≤ R := zero_le_one.trans rp
  have raw : CoreEstimate.raw P e (pin y₀.2.1) ≤ R := CoreEstimate.raw_bound d.ranges
  have coeff : CoreEstimate.raw P e (pin y₀.2.1) ≤
      R * P.qScale e.left e.right (pin y₀.2.1) := by
    change _ ≤ R * min 1 (CoreEstimate.raw P e (pin y₀.2.1))
    rw [mul_min_of_nonneg _ _ zp,mul_one]
    exact le_min raw (le_mul_of_one_le_left
      (by unfold CoreEstimate.raw GroupSystem.r; positivity) rp)
  have u : ‖(pre y₀.2).2.2‖ = ‖P.vRel e.left e.right (pin y₀.2.1)‖ := by
    rw [d.diff,Prod.snd_sub]
    exact norm_sub_rev _ _
  rw [u]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) qp.le)
  refine le_trans ?_ (coeff.trans ((mul_le_mul_of_nonneg_left
    (a.trans (mul_le_mul_of_nonneg_left d.speeds.2 (zero_le_one.trans cal₀.cq))) zp).trans_eq
      (by unfold R; ring)))
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _)))

lemma Data.early (qp : 0 < q) (mp : 0 ≤ M) (level : 1 ≤ f.Dscale) :
    -(M*r/q) ≤ y₀.2.1 := by
  have p : f.p ≤ r := by
    rw [f.relations.1]
    exact (div_le_self (Marks.radius_pos P.hN f.hQ).le (Real.one_le_sqrt.mpr level)).trans d.floor
  have s : M*f.h ≤ M*r/q := by
    unfold Profile.h
    rw [←mul_div_assoc]
    have rp := f.p_pos.trans_le p
    have h := d.speeds.1
    gcongr
  have l : |y₀.2.1-f.tau| ≤ M*f.h := by
    rw [width_eq f d.speed]
    exact d.dates.1
  linarith only [(abs_le.mp l).1,s,f.htau.1]

end
end CoulombR12.ScatterPrice
