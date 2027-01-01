import CoulombR12.PathTriple.Sum

/-! After paying the first two tests at fixed outer phases, integrate the final free edge. -/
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

variable (F : FlowData a T) (k : Bin n C) (x w : PhasePoint)

def last (g : PhasePoint → PairIntegral.Pair) : Triple :=
  fun y z s t v => g z y s t * edge F k z w v

lemma last_bound (cn : 0 ≤ C) (p : 0 < (n:ℝ)) (an : 0 ≤ A) (g : PhasePoint → PairIntegral.Pair)
    (bound : ∀ z, PairIntegral.cost (Icc (-a) T) (g z) ≤ ENNReal.ofReal (A*pay n)) :
    total (Icc (-a) T) (last F k w g) ≤ ENNReal.ofReal (A*mass F C*pay n) := by
  have g₀ := (LaunchPrice.positive p).2.2.2.2.2
  have l (z y : PhasePoint) (s t : ℝ) : slice (Icc (-a) T) (last F k w g) z y s t =
      g z y s t * W F C k.p k.q z w :=
    lintegral_const_mul _ (edge_m F k measurable_const measurable_const measurable_id)
  have j (z : PhasePoint) : (∫⁻ y, phases (Icc (-a) T) (last F k w g) z y) ≤
      ENNReal.ofReal (A*pay n) * W F C k.p k.q z w := by
    unfold phases
    simp_rw [l]
    exact (scalar (g z) (finite F k z w) (Icc (-a) T)).le.trans (mul_le_mul_left (bound z) _)
  refine (lintegral_mono j).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (PairIntegral.W_right F k cn w) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end CoulombR12.PathTriple
