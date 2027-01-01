import CoulombR12.SeparatedLaunch.Split

/-! Integrate in phase and time with their true product measure and display the two residual scale factors. -/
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

theorem price (rp : 0 < r) (x z : PhasePoint) :
    cost (Icc (-a) T) (far b₀ i j x z) ≤ ENNReal.ofReal (bill F i j r) := by
  let g (k : PhasePoint × ℝ) := small F i x z r k + ticket b₀ i x z r k
  have m : Measurable g := (small_m ..).add (ticket_m ..)
  have a₀ : Measurable fun k => ENNReal.ofReal (inc F i j) * g k := measurable_const.mul m
  have l : cost (Icc (-a) T) (far b₀ i j x z) ≤
      ∫⁻ k, ENNReal.ofReal (inc F i j) * g k ∂(volume.prod (volume.restrict (Icc (-a) T))) := by
    rw [lintegral_prod _ a₀.aemeasurable]
    exact lintegral_mono (fun y => setLIntegral_mono' measurableSet_Icc
      (fun s hs => fixed b₀ i j hs rp x y z))
  have c := b₀.cp_pos
  have p := i.pp
  have w := TwoChords.unitBallVolumeR3_pos
  have v := b₀.tp
  refine l.trans ?_
  rw [lintegral_const_mul _ m,bill,ENNReal.ofReal_mul (inc_pos i j F c).le,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  apply mul_le_mul_right
  unfold g
  rw [lintegral_add_left (small_m ..)]
  exact add_le_add (small_price F i x z c.le rp.le) (ticket_price b₀ i x z rp)

def weight (i j : Bin n C) := (i.q*j.p^2*j.q)⁻¹

def prefactor (F : FlowData a T) (C : ℝ) :=
  duration F * unitBallVolumeR3 * C^4

lemma prefactor_nn (F : FlowData a T) (C : ℝ) : 0 ≤ prefactor F C := by
  unfold prefactor
  positivity [FreeDwell.duration_pos F,TwoChords.unitBallVolumeR3_pos]

lemma bill_eq (F : FlowData a T) (r : ℝ) :
    bill F i j r = prefactor F C *
      (4*Real.pi*(weight i j*r^2) + 8*(weight i j*(r⁻¹*tolerance n))) := by
  have p := i.pp
  have q := i.qp
  have t := j.pp
  have u := j.qp
  unfold bill inc factor prefactor weight
  field_simp
  ring

end
end CoulombR12.SeparatedLaunch
