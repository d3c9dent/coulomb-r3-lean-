import CoulombR12.FreeLaunch.Rules

/-! A single Borel register for a fixed pair of endpoints. Position translation is charged by the three-dimensional ball, before discarding the admitting histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeLaunch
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
open LaunchTest (ordinary test event passing last buffer tolerance)
open Returns (growth growth_pos)
open Exceptional (good Curve)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ}

variable (b₀ : Rules F C n) (i j : Bin n C)

/-- One ordinary launch test. Its time bound is the *last* valid prefix
of the fixed regular curve. -/
def stop (x : PhasePoint) :=
  last F.toDensity b₀.K₁ b₀.L b₀.d b₀.D b₀.m (half n)
    (ordinary F.toDensity x) (tolerance n)

def launches (x z : PhasePoint) :=
  event F.toDensity b₀.K₁ b₀.d (half n) (stop b₀ x)
    (ordinary F.toDensity x) (ordinary F.toDensity z)

lemma launches_m (x z : PhasePoint) : MeasurableSet (launches b₀ x z) :=
  LaunchTest.event_meas _ b₀.range.closed _ _ _ _ _

lemma clock (hs : s ∈ Icc 0 T) (k : score b₀ x s ≤ tolerance n) :
    s ≤ stop b₀ x :=
  LaunchTest.le_last (show s ∈ passing F.toDensity b₀.K₁ b₀.L b₀.d b₀.D b₀.m (half n)
    (ordinary F.toDensity x) (tolerance n) from ⟨hs,k⟩)

lemma volume_le (x : PhasePoint) (tar : Target b₀ z) :
    volume (launches b₀ x z) ≤ ENNReal.ofReal (tolerance n) := by
  have mx : stop b₀ x ∈ passing F.toDensity b₀.K₁ b₀.L b₀.d b₀.D b₀.m (half n)
      (ordinary F.toDensity x) (tolerance n) := LaunchTest.last_spec F.origin.2 b₀.tp.le
  rw [launches,LaunchTest.reg_volume F.toDensity b₀.range]
  exact ENNReal.ofReal_le_ofReal ((LaunchTest.reg_le tar).trans mx.2)

def record (p : ℝ) (x z : PhasePoint) :=
  LaunchTest.register F.toDensity (ordinary F.toDensity x) p (launches b₀ x z)

lemma recorded (p : ℝ) (x z : PhasePoint) :
    MeasurableSet (record b₀ p x z) :=
  (measurableSet_closedBall.prod (launches_m b₀ x z)).preimage
    (LaunchTest.unit_volume F.toDensity (ordinary F.toDensity x)).measurable

lemma register_volume (pn : 0 ≤ p) (x : PhasePoint) (tar : Target b₀ z) :
    volume (record b₀ p x z) ≤
      ENNReal.ofReal (unitBallVolumeR3*(2*p)^3*tolerance n) := by
  rw [record,LaunchTest.register,(LaunchTest.unit_volume _ _).measure_preimage
    (measurableSet_closedBall.prod (launches_m b₀ x z)).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,
    TwoChords.volume_closedBall_R3 _ (by positivity),
    ENNReal.ofReal_mul (by positivity [TwoChords.unitBallVolumeR3_pos] :
      0 ≤ unitBallVolumeR3 * (2*p)^3)]
  exact mul_le_mul_right (volume_le b₀ x tar) _

lemma contact (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (lag : b₀.d ≤ |t-s|) (read : y ∈ b₀.K)
    (hit : ‖(coast F t y - coast F t z).1‖ ≤ C*LaunchPrice.scale n) :
    (F.toDensity.move 0 s y).2 ∈
      Exceptional.contacts F.toDensity b₀.K (s,(F.toDensity.move 0 s y).1)
        (ordinary F.toDensity z) b₀.d (C*LaunchPrice.scale n) (Icc 0 T) := by
  refine ⟨t,ht,ht,?_,lag,?_⟩
  · change F.toDensity.move s 0 (F.toDensity.move 0 s y) ∈ _
    rw [F.toDensity.move_comp F.origin hs F.origin,F.toDensity.move_self F.origin]
    exact read
  · change dist (F.toDensity.move s t (F.toDensity.move 0 s y)).1
      (F.toDensity.move 0 t z).1 ≤ _
    rw [F.toDensity.move_comp F.origin hs ht,dist_eq_norm]
    rw [CycleVisit.pos F ht.1] at hit
    exact hit

end
end CoulombR12.FreeLaunch
