import CoulombR12.PathPair.Accept

/-! Every admitted contribution belongs to one of the two negative strips, the very short strip, the local lag bands, or the recorded launch set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathPair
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
open PairIntegral (Pair cost raw raw_m keep Borel kept_m Paid early close strip sep span)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E : ℝ}

variable (b₀ : Rules F C n) (i j : Bin n C)

lemma cover (fi : fine i) (fj : fine j) (E : ℝ) (x y z : PhasePoint)
    (s t : ℝ) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T) :
    restricted b₀ i j E x z y s t ≤ major b₀ i j E x z y s t := by
  unfold restricted keep major
  by_cases k : eligible b₀ i j E x y z s t
  swap
  · rw [ite_eq_right k];exact bot_le
  rw [ite_eq_left k]
  by_cases h : raw F i j x z y s t = 0
  · rw [h];exact bot_le
  rcases lt_or_ge s 0 with l|l
  · apply le_add_right
    apply le_add_right
    apply le_add_right
    apply le_add_right
    rw [strip,keep,ite_eq_left (PairIntegral.in_early i k.1.1 l)]
  rcases lt_or_ge t 0 with r|r
  · apply le_add_right
    apply le_add_right
    apply le_add_right
    apply le_add_left
    rw [strip,keep,ite_eq_left (PairIntegral.in_early j k.1.2.1 r),PairIntegral.raw_rev]
  rcases le_or_gt b₀.d |t-s| with g|g
  · exact le_add_left (SeparatedLaunch.captured b₀ i j k.1 l r g fi fj h).ge
  apply le_add_right
  rcases k.2 with u|e
  · exact le_add_left (MiddleLag.covers F i j hs ht u (g.le.trans b₀.du) x y z)
  rcases le_total (gap n) |t-s| with u|u
  · exact le_add_left (MiddleLag.covers F i j hs ht u (g.le.trans b₀.du) x y z)
  apply le_add_right
  apply le_add_left
  rw [strip,keep,ite_eq_left (PairIntegral.in_close F i j b₀.one b₀.cp fi fj hs ht e u h)]

def narrow (F : FlowData a T) (C E : ℝ) :=
  constant F C*C + constant F C*C + constant F C*span F C E +
    12 * MiddleLag.fixed C + SeparatedLaunch.constant F C

def fee (F : FlowData a T) (C E : ℝ) := max (full F C) (narrow F C E)

lemma full_nn (F : FlowData a T) (cp : 1 ≤ C) : 0 ≤ full F C :=
  mul_nonneg (FreeDwell.constant_pos F (zero_lt_one.trans_le cp)).le
    (sub_nonneg.mpr (FreeDwell.ab F))

lemma fee_nn (F : FlowData a T) (cp : 1 ≤ C) (E : ℝ) : 0 ≤ fee F C E :=
  (full_nn F cp).trans (le_max_left ..)

end
end CoulombR12.PathPair
