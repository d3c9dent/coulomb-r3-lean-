import CoulombR12.PathTriple.Forms

/-! Measurability of the first summand suffices for the finite decomposition of a triple. -/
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

variable {f g : Triple}

lemma plus (h : Borel f) (I : Set ℝ) :
    total I (fun y z s t v => f y z s t v + g y z s t v) = total I f + total I g := by
  have l (y z : PhasePoint) (s t : ℝ) : Measurable (f y z s t) :=
    h.make measurable_const measurable_const measurable_const measurable_const measurable_id
  have u (z : PhasePoint) :
      PairIntegral.cost I (slice I (fun y z s t v => f y z s t v + g y z s t v) z) =
        PairIntegral.cost I (slice I f z) + PairIntegral.cost I (slice I g z) := by
    rw [←(h.pair I z).sum]
    unfold slice
    simp_rw [lintegral_add_left (l _ _ _ _)]
  change (∫⁻ z, PairIntegral.cost I (slice I (fun y z s t v => f y z s t v + g y z s t v) z)) = _
  simp_rw [u,lintegral_add_left (h.cost I)]
  rfl

lemma swap (h : Borel f) (I : Set ℝ) :
    total I f = ∫⁻ y, ∫⁻ z, phases I f z y :=
  lintegral_lintegral_swap (f:=phases I f) (h.phases I).aemeasurable

lemma finite (F : FlowData a T) (i : Bin n C) (x y : PhasePoint) :
    W F C i.p i.q x y ≠ ∞ := by
  rw [FreeDwell.W_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne

lemma scalar (f : PairIntegral.Pair) {r : ℝ≥0∞} (rh : r ≠ ∞) (I : Set ℝ) :
    PairIntegral.cost I (fun y s t => f y s t*r) = PairIntegral.cost I f * r := by
  unfold PairIntegral.cost
  simp_rw [lintegral_mul_const' r _ rh]

end
end CoulombR12.PathTriple
