import CoulombR12.FreeDwell.Radial
import CoulombR3.Section3.DoublePhase

/-! Pay for a fixed first time by the position volume and a velocity potential centred at the second outer flight. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeDwell
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast gain gp travel_bound)
open ShortFlow (path slope path_eq)
open OneKernel (Track)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t l r d p q u v C E D L R K : ℝ} {F : FlowData a T}
  {x y z w : PhasePoint} {I : Set ℝ}

def slab (x : R3) (p : ℝ) := (closedBall x p).indicator (fun _ => (1:ℝ≥0∞))

def tube (x z : R3) (p r : ℝ) (y : PhasePoint) :=
  slab x p y.1 * cap r (y.2-z)

lemma slab_m (x : R3) (p : ℝ) : Measurable (slab x p) :=
  measurable_const.indicator measurableSet_closedBall

lemma tube_m (x z : R3) (p r : ℝ) : Measurable (tube x z p r) :=
  ((slab_m x p).comp measurable_fst).mul
    ((cap_m r).comp (measurable_snd.sub measurable_const))

lemma tube_price (hs : s ∈ Icc (-a) T) (pn : 0 ≤ p) (rn : 0 ≤ r) (x z : R3) :
    (∫⁻ y, tube x z p r (coast F s y)) =
      ENNReal.ofReal (unitBallVolumeR3*p^3 * (2*Real.pi*r^2)) := by
  have h : MeasurePreserving (coast F s) volume volume :=
    CycleLocal.orbit_vol _ _ hs.2
  have b : Measurable (fun v : R3 => cap r (v-z)) :=
    (cap_m r).comp (measurable_id.sub measurable_const)
  rw [h.lintegral_comp (tube_m x z p r),Measure.volume_eq_prod]
  refine (lintegral_prod_mul (slab_m x p).aemeasurable b.aemeasurable).trans ?_
  rw [cap_price rn z,slab,lintegral_indicator measurableSet_closedBall,setLIntegral_one,
    TwoChords.volume_closedBall_R3 _ pn,
    ←ENNReal.ofReal_mul (by positivity [TwoChords.unitBallVolumeR3_pos])]

lemma first (C p q : ℝ) (x y : PhasePoint) :
    atom C p q (x-y) ≤ ENNReal.ofReal ((p^3*q)⁻¹) * slab x.1 (C*p) y.1 := by
  by_cases h : x-y ∈ Lag.box (C*p) (C*q)
  · have u : y.1 ∈ closedBall x.1 (C*p) := by
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      exact (Lag.box_mem.mp h).1
    rw [atom,indicator_of_mem h,slab,indicator_of_mem u,mul_one]
  rw [atom,indicator_of_notMem h]
  exact bot_le

def amount (F : FlowData a T) (C p q r u : ℝ) :=
  (p^3*q)⁻¹ * factor F C r u *
    (unitBallVolumeR3*(C*p)^3 * (2*Real.pi*(extent F C u)^2))

lemma slice (hs : s ∈ Icc (-a) T) (cp : 1 ≤ C) (pp : 0 < p) (qp : 0 < q)
    (rp : 0 < r) (up : 0 < u) (b : r ≤ C*u) (x z : PhasePoint) :
    (∫⁻ y, atom C p q (x-coast F s y) * W F C r u y z) ≤
      ENNReal.ofReal (amount F C p q r u) := by
  have c := zero_lt_one.trans_le cp
  have w := factor_pos F c rp up
  have ex : 0 ≤ extent F C u := by unfold extent;positivity [pos F]
  let K := ENNReal.ofReal ((p^3*q)⁻¹) * ENNReal.ofReal (factor F C r u)
  have h (y : PhasePoint) :
      atom C p q (x-coast F s y) * W F C r u y z ≤
        K * tube x.1 (coast F s z).2 (C*p) (extent F C u) (coast F s y) :=
    (mul_le_mul' (first ..) (radial hs cp rp up b)).trans_eq (mul_mul_mul_comm ..)
  refine (lintegral_mono h).trans_eq ?_
  unfold K
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    tube_price hs (by positivity) ex,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity),amount]

end
end CoulombR12.FreeDwell
