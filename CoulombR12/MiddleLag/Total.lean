import CoulombR12.MiddleLag.Powers
import CoulombR12.PairIntegral.Paid

/-! Pay the two possible sizes of the local lag with a uniform constant. -/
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

open PairIntegral (Paid)

lemma both (n₁ : 1 ≤ (n:ℝ)) (cn : 0 ≤ C) (fi : fine i) (fj : fine j)
    (x z : PhasePoint) :
    Paid (Icc (-a) T) n (12 * fixed C) (pair F i j x z) := by
  have p := zero_lt_one.trans_le n₁
  have f := fixed_nn C
  have g := (LaunchPrice.positive p).2.2.2.1
  have s := (LaunchPrice.positive p).2.2.2.2.1
  have k : Paid (Icc (-a) T) n (4*fixed C)
      (band F i j (gap n) (LaunchPrice.split n) x z) :=
    ⟨by positivity,band_m ..,(total F i j n₁ cn fi fj g s.le x z).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cheap n₁).1 (by positivity)))⟩
  have l : Paid (Icc (-a) T) n (8*fixed C)
      (band F i j (LaunchPrice.split n) 2 x z) :=
    ⟨by positivity,band_m ..,(total F i j n₁ cn fi fj s (by norm_num) x z).trans
      (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (cheap n₁).2
        (show 0 ≤ 4 * fixed C by positivity)).trans_eq (by ring)))⟩
  exact (k.add l p).weaken p (by linarith)

end
end CoulombR12.MiddleLag
