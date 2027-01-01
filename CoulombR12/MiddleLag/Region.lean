import CoulombR12.PairIntegral.Duration
import CoulombR12.CycleLocal.Positions

/-! At a fixed pair of short-separated times the two observation balls control the full phase volume. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MiddleLag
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
open PairIntegral (cost raw raw_m edge active upper keep Borel kept_m)
variable (F : FlowData a T) (i j : Bin n C) {E : ℝ}

def region (x z : PhasePoint) (s t : ℝ) :=
  CycleLocal.atTwo (coast F) s t ⁻¹'
    (closedBall (coast F s x).1 (C*i.p) ×ˢ closedBall (coast F t z).1 (C*j.p))

lemma region_m (x z : PhasePoint) (s t : ℝ) :
    MeasurableSet (region F i j x z s t) :=
  (measurableSet_closedBall.prod measurableSet_closedBall).preimage
    (CycleLocal.atTwo_m F.toDensity 0 s t)

lemma mem (k : raw F i j x z y s t ≠ 0) : y ∈ region F i j x z s t := by
  change (coast F s y).1 ∈ closedBall (coast F s x).1 (C*i.p) ∧
    (coast F t y).1 ∈ closedBall (coast F t z).1 (C*j.p)
  rw [mem_closedBall,mem_closedBall,dist_comm,dist_eq_norm,dist_eq_norm]
  exact ⟨(Lag.box_mem.mp (active F i (left_ne_zero_of_mul k))).1,
    (Lag.box_mem.mp (active F j (right_ne_zero_of_mul k))).1⟩

def density := ENNReal.ofReal ((i.p^3*i.q)⁻¹) * ENNReal.ofReal ((j.p^3*j.q)⁻¹)

lemma cap (x z : PhasePoint) (s t : ℝ) :
    (∫⁻ y, raw F i j x z y s t) ≤ density i j * volume (region F i j x z s t) := by
  rw [←setLIntegral_const,←lintegral_indicator (region_m ..)]
  refine lintegral_mono (fun y => ?_)
  by_cases l : raw F i j x z y s t = 0
  · exact l.le.trans bot_le
  rw [indicator_of_mem (mem F i j l)]
  exact mul_le_mul' (upper ..) (upper ..)

lemma measure (cn : 0 ≤ C) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (dp : 0 < d) (lo : d ≤ |t-s|) (hi : |t-s| ≤ Local.localTime F.toDensity.M)
    (x z : PhasePoint) :
    volume (region F i j x z s t) ≤ ENNReal.ofReal (((14/15:ℝ)*d)⁻¹ ^ 3) *
      (ENNReal.ofReal (unitBallVolumeR3*(C*i.p)^3) *
        ENNReal.ofReal (unitBallVolumeR3*(C*j.p)^3)) := by
  have h := i.pp
  have k := j.pp
  refine (CycleLocal.positions F 0 hs ht dp lo hi (A:=closedBall (coast F s x).1 (C*i.p))
    (B:=closedBall (coast F t z).1 (C*j.p)) measurableSet_closedBall
    measurableSet_closedBall).trans_eq ?_
  rw [TwoChords.volume_closedBall_R3 _ (by positivity),
    TwoChords.volume_closedBall_R3 _ (by positivity)]

end
end CoulombR12.MiddleLag
