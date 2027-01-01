import CoulombR12.PathTriple.Last

/-! When the second lag is large the last two tests can be paid first, without reversing either launch condition. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathTriple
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
open PairIntegral (raw raw_m edge edge_m mass)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E A B : ℝ}

variable (F : FlowData a T) (i : Bin n C) (x : PhasePoint)

def first (g : PhasePoint → PairIntegral.Pair) : Triple :=
  fun y z s t v => edge F i x y s * g y z t v

lemma edge_finite (x y : PhasePoint) (s : ℝ) : edge F i x y s ≠ ∞ :=
  ((PairIntegral.upper F i x y s).trans_lt ENNReal.ofReal_lt_top).ne

lemma first_fixed (g : PhasePoint → PairIntegral.Pair) (y z : PhasePoint) :
    phases (Icc (-a) T) (first F i x g) z y =
      W F C i.p i.q x y * (∫⁻ t in Icc (-a) T, ∫⁻ v in Icc (-a) T, g y z t v) := by
  unfold phases slice first
  simp_rw [lintegral_const_mul' _ _ (edge_finite F i x y _)]
  exact lintegral_mul_const _
    (edge_m F i measurable_const measurable_const measurable_id)

lemma first_bound (cn : 0 ≤ C) (p : 0 < (n:ℝ)) (an : 0 ≤ A) (g : PhasePoint → PairIntegral.Pair)
    (m : Borel (first F i x g))
    (bound : ∀ y, PairIntegral.cost (Icc (-a) T) (g y) ≤ ENNReal.ofReal (A*pay n)) :
    total (Icc (-a) T) (first F i x g) ≤ ENNReal.ofReal (A*mass F C*pay n) := by
  have g₀ := (LaunchPrice.positive p).2.2.2.2.2
  have j (y : PhasePoint) : (∫⁻ z, phases (Icc (-a) T) (first F i x g) z y) ≤
      W F C i.p i.q x y * ENNReal.ofReal (A*pay n) := by
    simp_rw [first_fixed,lintegral_const_mul' _ _ (finite F i x y)]
    exact mul_le_mul_right (bound y) _
  rw [swap m]
  refine (lintegral_mono j).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left (PairIntegral.W_left F i cn x) _).trans_eq ?_
  rw [mul_comm,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end CoulombR12.PathTriple
