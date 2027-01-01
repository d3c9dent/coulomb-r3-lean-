import CoulombR12.SeparatedLaunch.Tube

/-! The inner time integral is majorized by the full velocity tube and one bounded charge per recorded phase-time pair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SeparatedLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (Pair cost raw raw_m edge active upper keep Borel kept_m Paid)
open FreeLaunch (Rules Target admitted record)
open FreeDwell (cap factor duration tube slab)
open LaunchTest (tolerance)

variable (b₀ : Rules F C n) (i j : Bin n C)

def inc (F : FlowData a T) (i j : Bin n C) :=
  (i.p^3*i.q)⁻¹ * factor F C j.p j.q

lemma inc_pos (F : FlowData a T) (cn : 0 < C) :
    0 < inc F i j :=
  mul_pos (inv_pos.mpr (mul_pos (pow_pos i.pp _) i.qp)) (FreeDwell.factor_pos F cn j.pp j.qp)

lemma cutoff (rp : 0 < r) (x y z : R3) (v : R3) (p R : ℝ) :
    slab x p y * cap R (v-z) ≤ tube x z p r (y,v) + ENNReal.ofReal r⁻¹ := by
  have l : slab x p y ≤ 1 := indicator_le_self (closedBall x p) (fun _ => (1:ℝ≥0∞)) y
  refine (mul_le_mul_right (majorant rp R (v-z)) (slab x p y)).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left bot_le l)

lemma fixed (hs : s ∈ Icc (-a) T) (rp : 0 < r) (x y z : PhasePoint) :
    (∫⁻ t in Icc (-a) T, far b₀ i j x z y s t) ≤ ENNReal.ofReal (inc F i j) *
      (small F i x z r (y,s) + ticket b₀ i x z r (y,s)) := by
  by_cases l : (y,s) ∈ stage b₀ i x z
  · simp only [far,keep,ite_eq_left l]
    rw [PairIntegral.integrate,ticket,indicator_of_mem l,inc,
      ENNReal.ofReal_mul (inv_pos.mpr (mul_pos (pow_pos i.pp _) i.qp)).le]
    refine (mul_le_mul' (FreeDwell.first C i.p i.q (coast F s x) (coast F s y))
      (FreeDwell.radial hs b₀.cp j.pp j.qp j.up)).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul_right (cutoff rp (coast F s x).1 (coast F s y).1
      (coast F s z).2 (coast F s y).2 (C*i.p) (FreeDwell.extent F C j.q)) _
  simp only [far,keep,ite_eq_right l,lintegral_zero]
  exact bot_le

def bill (F : FlowData a T) (i j : Bin n C) (r : ℝ) :=
  inc F i j * (unitBallVolumeR3*(C*i.p)^3 * (2*Real.pi*r^2) * 2 +
    r⁻¹ * (unitBallVolumeR3*(2*(C*i.p))^3*tolerance n))

end
end CoulombR12.SeparatedLaunch
